import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228280 : CertTree := (.conflictDup 0 4 6 10)
theorem t228280_ok : checkTreeNode 11 72 16 [2,3,15,11,1,8,14,7,6,4] [] [] t228280 = true := by
  decide +kernel
def t228279 : CertTree := (.dual 1 [] [])
theorem t228279_ok : checkTreeNode 11 72 16 [2,3,0,11,1,8,14,7,6,4] [15] [] t228279 = true := by
  decide +kernel
def t228278 : CertTree := (.conflictDup 1 4 6 10)
theorem t228278_ok : checkTreeNode 11 72 16 [2,3,11,15,1,8,12,7,6,4] [] [] t228278 = true := by
  decide +kernel
def t228277 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228277_ok : checkTreeNode 11 72 16 [2,3,11,0,1,8,12,7,6,4] [15] [] t228277 = true := by
  decide +kernel
def t228276 : CertTree := (.conflictDup 1 5 6 9)
theorem t228276_ok : checkTreeNode 11 72 16 [2,3,15,8,1,11,14,7,6,4] [] [] t228276 = true := by
  decide +kernel
def t228275 : CertTree := (.dual 1 [] [])
theorem t228275_ok : checkTreeNode 11 72 16 [2,3,0,8,1,11,14,7,6,4] [15] [] t228275 = true := by
  decide +kernel
def t225347 : CertTree := (.branch false t228279 [(2,t228280)])
theorem t225347_ok : checkTreeNode 11 72 15 [2,3,0,11,1,8,14,7,6,4] [] [] t225347 = true := by
  dsimp only [t225347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228279_ok,t228280_ok]
  decide +kernel
def t225346 : CertTree := (.conflictDup 1 3 7 10)
theorem t225346_ok : checkTreeNode 11 72 15 [2,3,14,11,1,8,0,7,6,4] [] [] t225346 = true := by
  decide +kernel
def t225345 : CertTree := (.dual 1 [] [])
theorem t225345_ok : checkTreeNode 11 72 15 [2,3,0,11,1,8,0,7,6,4] [14] [] t225345 = true := by
  decide +kernel
def t225344 : CertTree := (.branch false t228277 [(3,t228278)])
theorem t225344_ok : checkTreeNode 11 72 15 [2,3,11,0,1,8,12,7,6,4] [] [] t225344 = true := by
  dsimp only [t225344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228277_ok,t228278_ok]
  decide +kernel
def t225343 : CertTree := (.branch false t228275 [(2,t228276)])
theorem t225343_ok : checkTreeNode 11 72 15 [2,3,0,8,1,11,14,7,6,4] [] [] t225343 = true := by
  dsimp only [t225343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228275_ok,t228276_ok]
  decide +kernel
def t225342 : CertTree := (.conflictDup 1 3 7 10)
theorem t225342_ok : checkTreeNode 11 72 15 [2,3,14,8,1,11,0,7,6,4] [] [] t225342 = true := by
  decide +kernel
def t225341 : CertTree := (.dual 1 [] [])
theorem t225341_ok : checkTreeNode 11 72 15 [2,3,0,8,1,11,0,7,6,4] [14] [] t225341 = true := by
  decide +kernel
def t219278 : CertTree := (.branch false t225345 [(2,t225346),(6,t225347)])
theorem t219278_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,0,7,6,4] [] [] t219278 = true := by
  dsimp only [t219278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225345_ok,t225346_ok,t225347_ok]
  decide +kernel
def t219277 : CertTree := (.advance 1 3 t225344)
theorem t219277_ok : checkTreeNode 11 72 14 [2,3,11,0,1,8,12,7,6,4] [] [] t219277 = true := by
  dsimp only [t219277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225344_ok]
  decide +kernel
def t219276 : CertTree := (.branch false t225341 [(2,t225342),(6,t225343)])
theorem t219276_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,0,7,6,4] [] [] t219276 = true := by
  dsimp only [t219276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225341_ok,t225342_ok,t225343_ok]
  decide +kernel
def t219275 : CertTree := (.conflictDup 3 6 6 8)
theorem t219275_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,7,13,6,4] [] [] t219275 = true := by
  decide +kernel
def t219274 : CertTree := (.conflictDup 1 3 4 7)
theorem t219274_ok : checkTreeNode 11 72 14 [2,3,13,11,1,8,7,0,6,4] [] [] t219274 = true := by
  decide +kernel
def t219273 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t219273_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,7,0,6,4] [13] [] t219273 = true := by
  decide +kernel
def t219272 : CertTree := (.conflictDup 4 7 7 9)
theorem t219272_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,7,13,6,4] [] [] t219272 = true := by
  decide +kernel
def t219271 : CertTree := (.conflictDup 0 3 5 7)
theorem t219271_ok : checkTreeNode 11 72 14 [2,3,13,8,1,11,7,0,6,4] [] [] t219271 = true := by
  decide +kernel
def t219270 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219270_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,7,0,6,4] [13] [] t219270 = true := by
  decide +kernel
def t219269 : CertTree := (.conflictDup 3 6 7 9)
theorem t219269_ok : checkTreeNode 11 72 14 [2,3,0,11,1,7,9,13,6,4] [] [] t219269 = true := by
  decide +kernel
def t219268 : CertTree := (.conflictDup 1 3 5 7)
theorem t219268_ok : checkTreeNode 11 72 14 [2,3,13,11,1,7,9,0,6,4] [] [] t219268 = true := by
  decide +kernel
def t219267 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t219267_ok : checkTreeNode 11 72 14 [2,3,0,11,1,7,9,0,6,4] [13] [] t219267 = true := by
  decide +kernel
def t219266 : CertTree := (.conflictDup 4 7 7 10)
theorem t219266_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,13,11,6,4] [] [] t219266 = true := by
  decide +kernel
def t219265 : CertTree := (.conflictDup 3 6 7 10)
theorem t219265_ok : checkTreeNode 11 72 14 [2,3,9,13,1,7,0,11,6,4] [] [] t219265 = true := by
  decide +kernel
def t219264 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t219264_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,0,11,6,4] [13] [] t219264 = true := by
  decide +kernel
def t219263 : CertTree := (.conflictDup 4 7 7 9)
theorem t219263_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,11,13,6,4] [] [] t219263 = true := by
  decide +kernel
def t219262 : CertTree := (.conflictDup 0 3 3 5)
theorem t219262_ok : checkTreeNode 11 72 14 [2,3,9,13,1,7,11,0,6,4] [] [] t219262 = true := by
  decide +kernel
def t219261 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t219261_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,11,0,6,4] [13] [] t219261 = true := by
  decide +kernel
def t219260 : CertTree := (.conflictDup 3 6 7 9)
theorem t219260_ok : checkTreeNode 11 72 14 [2,3,0,7,1,11,9,13,6,4] [] [] t219260 = true := by
  decide +kernel
def t219259 : CertTree := (.conflictDup 2 4 5 7)
theorem t219259_ok : checkTreeNode 11 72 14 [2,3,13,7,1,11,9,0,6,4] [] [] t219259 = true := by
  decide +kernel
def t219258 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219258_ok : checkTreeNode 11 72 14 [2,3,0,7,1,11,9,0,6,4] [13] [] t219258 = true := by
  decide +kernel
def t219257 : CertTree := (.conflictDup 5 7 7 10)
theorem t219257_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,13,6,11,4] [] [] t219257 = true := by
  decide +kernel
def t219256 : CertTree := (.conflictDup 2 5 7 10)
theorem t219256_ok : checkTreeNode 11 72 14 [2,3,7,13,1,8,0,6,11,4] [] [] t219256 = true := by
  decide +kernel
def t219255 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t219255_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,0,6,11,4] [13] [] t219255 = true := by
  decide +kernel
def t219254 : CertTree := (.conflictDup 6 8 8 10)
theorem t219254_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,11,6,13,4] [] [] t219254 = true := by
  decide +kernel
def t219253 : CertTree := (.conflictDup 0 4 5 8)
theorem t219253_ok : checkTreeNode 11 72 14 [2,3,7,13,1,8,11,6,0,4] [] [] t219253 = true := by
  decide +kernel
def t219252 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219252_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,11,6,0,4] [13] [] t219252 = true := by
  decide +kernel
def t205897 : CertTree := (.conflictDup 3 5 7 9)
theorem t205897_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,11,7,6,4] [] [] t205897 = true := by
  decide +kernel
def t205896 : CertTree := (.conflictDup 0 3 7 10)
theorem t205896_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,11,7,6,4] [] [] t205896 = true := by
  decide +kernel
def t205895 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205895_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,11,7,6,4] [12] [] t205895 = true := by
  decide +kernel
def t205894 : CertTree := (.advance 7 9 t219278)
theorem t205894_ok : checkTreeNode 11 72 13 [2,3,0,11,1,8,0,7,6,4] [] [] t205894 = true := by
  dsimp only [t205894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219278_ok]
  decide +kernel
def t205893 : CertTree := (.advance 7 9 t219277)
theorem t205893_ok : checkTreeNode 11 72 13 [2,3,11,0,1,8,12,7,6,4] [] [] t205893 = true := by
  dsimp only [t205893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219277_ok]
  decide +kernel
def t205892 : CertTree := (.conflictDup 3 5 7 9)
theorem t205892_ok : checkTreeNode 11 72 13 [2,3,11,12,1,8,0,7,6,4] [] [] t205892 = true := by
  decide +kernel
def t205891 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t205891_ok : checkTreeNode 11 72 13 [2,3,11,0,1,8,0,7,6,4] [12] [] t205891 = true := by
  decide +kernel
def t205890 : CertTree := (.conflictDup 4 6 7 9)
theorem t205890_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,11,7,6,4] [] [] t205890 = true := by
  decide +kernel
def t205889 : CertTree := (.conflictDup 0 3 7 10)
theorem t205889_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,11,7,6,4] [] [] t205889 = true := by
  decide +kernel
def t205888 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205888_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,11,7,6,4] [12] [] t205888 = true := by
  decide +kernel
def t205887 : CertTree := (.advance 7 9 t219276)
theorem t205887_ok : checkTreeNode 11 72 13 [2,3,0,8,1,11,0,7,6,4] [] [] t205887 = true := by
  dsimp only [t205887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219276_ok]
  decide +kernel
def t205886 : CertTree := (.conflictDup 3 6 7 10)
theorem t205886_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,7,11,6,4] [] [] t205886 = true := by
  decide +kernel
def t205885 : CertTree := (.conflictDup 0 3 7 9)
theorem t205885_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,7,11,6,4] [] [] t205885 = true := by
  decide +kernel
def t205884 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205884_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,7,11,6,4] [12] [] t205884 = true := by
  decide +kernel
def t205883 : CertTree := (.branch false t219273 [(2,t219274),(7,t219275)])
theorem t205883_ok : checkTreeNode 11 72 13 [2,3,0,11,1,8,7,0,6,4] [] [] t205883 = true := by
  dsimp only [t205883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219273_ok,t219274_ok,t219275_ok]
  decide +kernel
def t205882 : CertTree := (.conflictDup 3 6 7 10)
theorem t205882_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,7,11,6,4] [] [] t205882 = true := by
  decide +kernel
def t205881 : CertTree := (.conflictDup 2 5 7 10)
theorem t205881_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,7,11,6,4] [] [] t205881 = true := by
  decide +kernel
def t205880 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205880_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,7,11,6,4] [12] [] t205880 = true := by
  decide +kernel
def t205879 : CertTree := (.branch false t219270 [(2,t219271),(7,t219272)])
theorem t205879_ok : checkTreeNode 11 72 13 [2,3,0,8,1,11,7,0,6,4] [] [] t205879 = true := by
  dsimp only [t205879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219270_ok,t219271_ok,t219272_ok]
  decide +kernel
def t205878 : CertTree := (.conflictDup 1 4 7 10)
theorem t205878_ok : checkTreeNode 11 72 13 [2,3,11,8,1,0,7,12,6,4] [] [] t205878 = true := by
  decide +kernel
def t205877 : CertTree := (.conflictDup 2 4 5 7)
theorem t205877_ok : checkTreeNode 11 72 13 [2,3,11,8,1,12,7,0,6,4] [] [] t205877 = true := by
  decide +kernel
def t205876 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205876_ok : checkTreeNode 11 72 13 [2,3,11,8,1,0,7,0,6,4] [12] [] t205876 = true := by
  decide +kernel
def t205875 : CertTree := (.conflictDup 5 7 7 10)
theorem t205875_ok : checkTreeNode 11 72 13 [2,3,8,0,1,12,7,9,6,4] [] [] t205875 = true := by
  decide +kernel
def t205874 : CertTree := (.conflictDup 0 5 6 10)
theorem t205874_ok : checkTreeNode 11 72 13 [2,3,8,12,1,0,7,9,6,4] [] [] t205874 = true := by
  decide +kernel
def t205873 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t205873_ok : checkTreeNode 11 72 13 [2,3,8,0,1,0,7,9,6,4] [12] [] t205873 = true := by
  decide +kernel
def t205872 : CertTree := (.conflictDup 5 7 7 10)
theorem t205872_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,12,9,6,4] [] [] t205872 = true := by
  decide +kernel
def t205871 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t205871_ok : checkTreeNode 11 72 13 [2,3,11,12,1,7,0,9,6,4] [] [] t205871 = true := by
  decide +kernel
def t205870 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t205870_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,0,9,6,4] [12] [] t205870 = true := by
  decide +kernel
def t205869 : CertTree := (.branch false t219267 [(2,t219268),(7,t219269)])
theorem t205869_ok : checkTreeNode 11 72 13 [2,3,0,11,1,7,9,0,6,4] [] [] t205869 = true := by
  dsimp only [t205869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219267_ok,t219268_ok,t219269_ok]
  decide +kernel
def t205868 : CertTree := (.branch false t219264 [(3,t219265),(6,t219266)])
theorem t205868_ok : checkTreeNode 11 72 13 [2,3,9,0,1,7,0,11,6,4] [] [] t205868 = true := by
  dsimp only [t205868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219264_ok,t219265_ok,t219266_ok]
  decide +kernel
def t205867 : CertTree := (.branch false t219261 [(3,t219262),(7,t219263)])
theorem t205867_ok : checkTreeNode 11 72 13 [2,3,9,0,1,7,11,0,6,4] [] [] t205867 = true := by
  dsimp only [t205867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219261_ok,t219262_ok,t219263_ok]
  decide +kernel
def t205866 : CertTree := (.conflictDup 3 6 6 8)
theorem t205866_ok : checkTreeNode 11 72 13 [2,3,0,7,1,12,11,9,6,4] [] [] t205866 = true := by
  decide +kernel
def t205865 : CertTree := (.conflictDup 2 4 7 10)
theorem t205865_ok : checkTreeNode 11 72 13 [2,3,12,7,1,0,11,9,6,4] [] [] t205865 = true := by
  decide +kernel
def t205864 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205864_ok : checkTreeNode 11 72 13 [2,3,0,7,1,0,11,9,6,4] [12] [] t205864 = true := by
  decide +kernel
def t205863 : CertTree := (.conflictDup 5 7 7 10)
theorem t205863_ok : checkTreeNode 11 72 13 [2,3,0,7,1,12,9,11,6,4] [] [] t205863 = true := by
  decide +kernel
def t205862 : CertTree := (.conflictDup 0 3 7 9)
theorem t205862_ok : checkTreeNode 11 72 13 [2,3,12,7,1,0,9,11,6,4] [] [] t205862 = true := by
  decide +kernel
def t205861 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205861_ok : checkTreeNode 11 72 13 [2,3,0,7,1,0,9,11,6,4] [12] [] t205861 = true := by
  decide +kernel
def t205860 : CertTree := (.branch false t219258 [(2,t219259),(7,t219260)])
theorem t205860_ok : checkTreeNode 11 72 13 [2,3,0,7,1,11,9,0,6,4] [] [] t205860 = true := by
  dsimp only [t205860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219258_ok,t219259_ok,t219260_ok]
  decide +kernel
def t205859 : CertTree := (.conflictDup 4 6 7 9)
theorem t205859_ok : checkTreeNode 11 72 13 [2,3,0,9,1,12,8,6,7,4] [] [] t205859 = true := by
  decide +kernel
def t205858 : CertTree := (.conflictDup 0 3 7 10)
theorem t205858_ok : checkTreeNode 11 72 13 [2,3,12,9,1,0,8,6,7,4] [] [] t205858 = true := by
  decide +kernel
def t205857 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t205857_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,8,6,7,4] [12] [] t205857 = true := by
  decide +kernel
def t205856 : CertTree := (.conflictDup 3 5 7 9)
theorem t205856_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,10,6,7,4] [] [] t205856 = true := by
  decide +kernel
def t205855 : CertTree := (.conflictDup 0 3 7 10)
theorem t205855_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,10,6,7,4] [] [] t205855 = true := by
  decide +kernel
def t205854 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205854_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,10,6,7,4] [12] [] t205854 = true := by
  decide +kernel
def t205853 : CertTree := (.conflictDup 4 6 7 9)
theorem t205853_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,10,6,7,4] [] [] t205853 = true := by
  decide +kernel
def t205852 : CertTree := (.conflictDup 0 3 7 10)
theorem t205852_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,10,6,7,4] [] [] t205852 = true := by
  decide +kernel
def t205851 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205851_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,10,6,7,4] [12] [] t205851 = true := by
  decide +kernel
def t205850 : CertTree := (.conflictDup 4 7 8 10)
theorem t205850_ok : checkTreeNode 11 72 13 [2,3,0,10,1,8,7,6,12,4] [] [] t205850 = true := by
  decide +kernel
def t205849 : CertTree := (.conflictDup 1 3 5 7)
theorem t205849_ok : checkTreeNode 11 72 13 [2,3,12,10,1,8,7,6,0,4] [] [] t205849 = true := by
  decide +kernel
def t205848 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205848_ok : checkTreeNode 11 72 13 [2,3,0,10,1,8,7,6,0,4] [12] [] t205848 = true := by
  decide +kernel
def t205847 : CertTree := (.conflictDup 4 7 7 9)
theorem t205847_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,7,6,12,4] [] [] t205847 = true := by
  decide +kernel
def t205846 : CertTree := (.conflictDup 1 4 5 8)
theorem t205846_ok : checkTreeNode 11 72 13 [2,3,12,8,1,10,7,6,0,4] [] [] t205846 = true := by
  decide +kernel
def t205845 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205845_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,7,6,0,4] [12] [] t205845 = true := by
  decide +kernel
def t205844 : CertTree := (.conflictDup 5 7 7 10)
theorem t205844_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,12,6,9,4] [] [] t205844 = true := by
  decide +kernel
def t205843 : CertTree := (.conflictDup 1 3 7 9)
theorem t205843_ok : checkTreeNode 11 72 13 [2,3,12,10,1,7,0,6,9,4] [] [] t205843 = true := by
  decide +kernel
def t205842 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t205842_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,0,6,9,4] [12] [] t205842 = true := by
  decide +kernel
def t205841 : CertTree := (.conflictDup 5 7 8 10)
theorem t205841_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,9,6,12,4] [] [] t205841 = true := by
  decide +kernel
def t205840 : CertTree := (.conflictDup 1 3 6 8)
theorem t205840_ok : checkTreeNode 11 72 13 [2,3,12,10,1,7,9,6,0,4] [] [] t205840 = true := by
  decide +kernel
def t205839 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205839_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,9,6,0,4] [12] [] t205839 = true := by
  decide +kernel
def t205838 : CertTree := (.conflictDup 3 6 6 8)
theorem t205838_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,12,6,9,4] [] [] t205838 = true := by
  decide +kernel
def t205837 : CertTree := (.conflictDup 2 4 7 10)
theorem t205837_ok : checkTreeNode 11 72 13 [2,3,12,7,1,10,0,6,9,4] [] [] t205837 = true := by
  decide +kernel
def t205836 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205836_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,0,6,9,4] [12] [] t205836 = true := by
  decide +kernel
def t205835 : CertTree := (.conflictDup 3 6 7 9)
theorem t205835_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,9,6,12,4] [] [] t205835 = true := by
  decide +kernel
def t205834 : CertTree := (.conflictDup 1 3 6 8)
theorem t205834_ok : checkTreeNode 11 72 13 [2,3,12,7,1,10,9,6,0,4] [] [] t205834 = true := by
  decide +kernel
def t205833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205833_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,9,6,0,4] [12] [] t205833 = true := by
  decide +kernel
def t205832 : CertTree := (.branch false t219255 [(3,t219256),(6,t219257)])
theorem t205832_ok : checkTreeNode 11 72 13 [2,3,7,0,1,8,0,6,11,4] [] [] t205832 = true := by
  dsimp only [t205832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219255_ok,t219256_ok,t219257_ok]
  decide +kernel
def t205831 : CertTree := (.branch false t219252 [(3,t219253),(8,t219254)])
theorem t205831_ok : checkTreeNode 11 72 13 [2,3,7,0,1,8,11,6,0,4] [] [] t205831 = true := by
  dsimp only [t205831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219252_ok,t219253_ok,t219254_ok]
  decide +kernel
def t181076 : CertTree := (.conflictDup 1 3 4 6)
theorem t181076_ok : checkTreeNode 11 72 12 [2,3,9,0,1,11,8,7,6,4] [] [] t181076 = true := by
  decide +kernel
def t181075 : CertTree := (.conflictDup 0 4 6 10)
theorem t181075_ok : checkTreeNode 11 72 12 [2,3,9,11,1,0,8,7,6,4] [] [] t181075 = true := by
  decide +kernel
def t181074 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t181074_ok : checkTreeNode 11 72 12 [2,3,9,0,1,0,8,7,6,4] [11] [] t181074 = true := by
  decide +kernel
def t181073 : CertTree := (.branch false t205895 [(2,t205896),(3,t205897)])
theorem t181073_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,11,7,6,4] [] [] t181073 = true := by
  dsimp only [t181073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205895_ok,t205896_ok,t205897_ok]
  decide +kernel
def t181072 : CertTree := (.advance 3 5 t205894)
theorem t181072_ok : checkTreeNode 11 72 12 [2,3,0,11,1,8,0,7,6,4] [] [] t181072 = true := by
  dsimp only [t181072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205894_ok]
  decide +kernel
def t181071 : CertTree := (.branch false t205891 [(3,t205892),(6,t205893)])
theorem t181071_ok : checkTreeNode 11 72 12 [2,3,11,0,1,8,0,7,6,4] [] [] t181071 = true := by
  dsimp only [t181071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205891_ok,t205892_ok,t205893_ok]
  decide +kernel
def t181070 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t181070_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,0,7,6,4] [11] [] t181070 = true := by
  decide +kernel
def t181069 : CertTree := (.branch false t205888 [(2,t205889),(5,t205890)])
theorem t181069_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,11,7,6,4] [] [] t181069 = true := by
  dsimp only [t181069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205888_ok,t205889_ok,t205890_ok]
  decide +kernel
def t181068 : CertTree := (.advance 4 6 t205887)
theorem t181068_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,0,7,6,4] [] [] t181068 = true := by
  dsimp only [t181068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205887_ok]
  decide +kernel
def t181067 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t181067_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,0,7,6,4] [] [] t181067 = true := by
  decide +kernel
def t181066 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t181066_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,0,7,6,4] [11] [] t181066 = true := by
  decide +kernel
def t181065 : CertTree := (.branch false t205884 [(2,t205885),(3,t205886)])
theorem t181065_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,7,11,6,4] [] [] t181065 = true := by
  dsimp only [t181065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205884_ok,t205885_ok,t205886_ok]
  decide +kernel
def t181064 : CertTree := (.advance 3 5 t205883)
theorem t181064_ok : checkTreeNode 11 72 12 [2,3,0,11,1,8,7,0,6,4] [] [] t181064 = true := by
  dsimp only [t181064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205883_ok]
  decide +kernel
def t181063 : CertTree := (.conflictDup 0 3 4 7)
theorem t181063_ok : checkTreeNode 11 72 12 [2,3,11,0,1,8,7,0,6,4] [] [] t181063 = true := by
  decide +kernel
def t181062 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t181062_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,7,0,6,4] [11] [] t181062 = true := by
  decide +kernel
def t181061 : CertTree := (.branch false t205880 [(2,t205881),(5,t205882)])
theorem t181061_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,7,11,6,4] [] [] t181061 = true := by
  dsimp only [t181061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205880_ok,t205881_ok,t205882_ok]
  decide +kernel
def t181060 : CertTree := (.advance 4 6 t205879)
theorem t181060_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,7,0,6,4] [] [] t181060 = true := by
  dsimp only [t181060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205879_ok]
  decide +kernel
def t181059 : CertTree := (.branch false t205876 [(5,t205877),(7,t205878)])
theorem t181059_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,7,0,6,4] [] [] t181059 = true := by
  dsimp only [t181059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205876_ok,t205877_ok,t205878_ok]
  decide +kernel
def t181058 : CertTree := (.dual 10002 [(370,p 0x2a520e4c8314418834618830c2),(618,p 0x2a520e44731439882c518828c2),(61,p 0x4a103463143188),(247,p 0x9420318c),(432,p 0x8420318c),(926,p 0x4210)] [])
theorem t181058_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,7,0,6,4] [11] [] t181058 = true := by
  decide +kernel
def t181057 : CertTree := (.branch false t205873 [(3,t205874),(5,t205875)])
theorem t181057_ok : checkTreeNode 11 72 12 [2,3,8,0,1,0,7,9,6,4] [] [] t181057 = true := by
  dsimp only [t181057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205873_ok,t205874_ok,t205875_ok]
  decide +kernel
def t181056 : CertTree := (.conflictDup 4 7 7 10)
theorem t181056_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,11,9,6,4] [] [] t181056 = true := by
  decide +kernel
def t181055 : CertTree := (.conflictDup 3 6 7 10)
theorem t181055_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,0,9,6,4] [] [] t181055 = true := by
  decide +kernel
def t181054 : CertTree := (.branch false t205870 [(3,t205871),(6,t205872)])
theorem t181054_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,0,9,6,4] [] [] t181054 = true := by
  dsimp only [t181054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205870_ok,t205871_ok,t205872_ok]
  decide +kernel
def t181053 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181053_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,0,9,6,4] [11] [] t181053 = true := by
  decide +kernel
def t181052 : CertTree := (.conflictDup 4 7 7 9)
theorem t181052_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,9,11,6,4] [] [] t181052 = true := by
  decide +kernel
def t181051 : CertTree := (.advance 3 5 t205869)
theorem t181051_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,9,0,6,4] [] [] t181051 = true := by
  dsimp only [t181051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205869_ok]
  decide +kernel
def t181050 : CertTree := (.conflictDup 0 3 5 7)
theorem t181050_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,9,0,6,4] [] [] t181050 = true := by
  decide +kernel
def t181049 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t181049_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,9,0,6,4] [11] [] t181049 = true := by
  decide +kernel
def t181048 : CertTree := (.advance 1 3 t205868)
theorem t181048_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,0,11,6,4] [] [] t181048 = true := by
  dsimp only [t181048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205868_ok]
  decide +kernel
def t181047 : CertTree := (.advance 1 3 t205867)
theorem t181047_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,11,0,6,4] [] [] t181047 = true := by
  dsimp only [t181047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205867_ok]
  decide +kernel
def t181046 : CertTree := (.conflictDup 1 3 3 5)
theorem t181046_ok : checkTreeNode 11 72 12 [2,3,9,11,1,7,0,0,6,4] [] [] t181046 = true := by
  decide +kernel
def t181045 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t181045_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,0,0,6,4] [11] [] t181045 = true := by
  decide +kernel
def t181044 : CertTree := (.branch false t205864 [(2,t205865),(5,t205866)])
theorem t181044_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,11,9,6,4] [] [] t181044 = true := by
  dsimp only [t181044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205864_ok,t205865_ok,t205866_ok]
  decide +kernel
def t181043 : CertTree := (.conflictDup 3 6 7 10)
theorem t181043_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,0,9,6,4] [] [] t181043 = true := by
  decide +kernel
def t181042 : CertTree := (.conflictDup 2 5 7 10)
theorem t181042_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,0,9,6,4] [] [] t181042 = true := by
  decide +kernel
def t181041 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181041_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,0,9,6,4] [11] [] t181041 = true := by
  decide +kernel
def t181040 : CertTree := (.branch false t205861 [(2,t205862),(5,t205863)])
theorem t181040_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,9,11,6,4] [] [] t181040 = true := by
  dsimp only [t181040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205861_ok,t205862_ok,t205863_ok]
  decide +kernel
def t181039 : CertTree := (.advance 4 6 t205860)
theorem t181039_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,9,0,6,4] [] [] t181039 = true := by
  dsimp only [t181039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205860_ok]
  decide +kernel
def t181038 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181038_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,9,0,6,4] [] [] t181038 = true := by
  decide +kernel
def t181037 : CertTree := (.dual 10002 [(370,p 0x2a520e4c8314418834618830c2),(618,p 0x2a520e44731439882c518828c2),(61,p 0x4a103463143188),(247,p 0x9420318c),(432,p 0x8420318c),(926,p 0x4210)] [])
theorem t181037_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,9,0,6,4] [11] [] t181037 = true := by
  decide +kernel
def t181036 : CertTree := (.branch false t205857 [(2,t205858),(5,t205859)])
theorem t181036_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,8,6,7,4] [] [] t181036 = true := by
  dsimp only [t181036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205857_ok,t205858_ok,t205859_ok]
  decide +kernel
def t181035 : CertTree := (.branch false t205854 [(2,t205855),(3,t205856)])
theorem t181035_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,10,6,7,4] [] [] t181035 = true := by
  dsimp only [t181035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205854_ok,t205855_ok,t205856_ok]
  decide +kernel
def t181034 : CertTree := (.branch false t205851 [(2,t205852),(5,t205853)])
theorem t181034_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,10,6,7,4] [] [] t181034 = true := by
  dsimp only [t181034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205851_ok,t205852_ok,t205853_ok]
  decide +kernel
def t181033 : CertTree := (.conflictDup 4 6 8 10)
theorem t181033_ok : checkTreeNode 11 72 12 [2,3,0,9,1,11,7,6,8,4] [] [] t181033 = true := by
  decide +kernel
def t181032 : CertTree := (.conflictDup 1 3 7 9)
theorem t181032_ok : checkTreeNode 11 72 12 [2,3,11,9,1,0,7,6,8,4] [] [] t181032 = true := by
  decide +kernel
def t181031 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181031_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,7,6,8,4] [11] [] t181031 = true := by
  decide +kernel
def t181030 : CertTree := (.branch false t205848 [(2,t205849),(8,t205850)])
theorem t181030_ok : checkTreeNode 11 72 12 [2,3,0,10,1,8,7,6,0,4] [] [] t181030 = true := by
  dsimp only [t181030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205848_ok,t205849_ok,t205850_ok]
  decide +kernel
def t181029 : CertTree := (.conflictDup 3 6 7 10)
theorem t181029_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,7,6,10,4] [] [] t181029 = true := by
  decide +kernel
def t181028 : CertTree := (.conflictDup 1 3 8 10)
theorem t181028_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,7,6,10,4] [] [] t181028 = true := by
  decide +kernel
def t181027 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181027_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,7,6,10,4] [11] [] t181027 = true := by
  decide +kernel
def t181026 : CertTree := (.branch false t205845 [(2,t205846),(8,t205847)])
theorem t181026_ok : checkTreeNode 11 72 12 [2,3,0,8,1,10,7,6,0,4] [] [] t181026 = true := by
  dsimp only [t181026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205845_ok,t205846_ok,t205847_ok]
  decide +kernel
def t181025 : CertTree := (.conflictDup 3 6 7 10)
theorem t181025_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,10,6,9,4] [] [] t181025 = true := by
  decide +kernel
def t181024 : CertTree := (.conflictDup 0 3 6 8)
theorem t181024_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,10,6,9,4] [] [] t181024 = true := by
  decide +kernel
def t181023 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181023_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,10,6,9,4] [11] [] t181023 = true := by
  decide +kernel
def t181022 : CertTree := (.branch false t205842 [(2,t205843),(6,t205844)])
theorem t181022_ok : checkTreeNode 11 72 12 [2,3,0,10,1,7,0,6,9,4] [] [] t181022 = true := by
  dsimp only [t181022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205842_ok,t205843_ok,t205844_ok]
  decide +kernel
def t181021 : CertTree := (.branch false t205839 [(2,t205840),(8,t205841)])
theorem t181021_ok : checkTreeNode 11 72 12 [2,3,0,10,1,7,9,6,0,4] [] [] t181021 = true := by
  dsimp only [t181021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205839_ok,t205840_ok,t205841_ok]
  decide +kernel
def t181020 : CertTree := (.conflictDup 3 6 7 9)
theorem t181020_ok : checkTreeNode 11 72 12 [2,3,0,9,1,7,0,6,11,4] [] [] t181020 = true := by
  decide +kernel
def t181019 : CertTree := (.conflictDup 3 6 6 8)
theorem t181019_ok : checkTreeNode 11 72 12 [2,3,0,9,1,7,11,6,0,4] [] [] t181019 = true := by
  decide +kernel
def t181018 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t181018_ok : checkTreeNode 11 72 12 [2,3,11,9,1,7,0,6,0,4] [] [] t181018 = true := by
  decide +kernel
def t181017 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t181017_ok : checkTreeNode 11 72 12 [2,3,0,9,1,7,0,6,0,4] [11] [] t181017 = true := by
  decide +kernel
def t181016 : CertTree := (.conflictDup 5 7 7 9)
theorem t181016_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,10,6,11,4] [] [] t181016 = true := by
  decide +kernel
def t181015 : CertTree := (.conflictDup 1 4 5 8)
theorem t181015_ok : checkTreeNode 11 72 12 [2,3,9,11,1,7,10,6,0,4] [] [] t181015 = true := by
  decide +kernel
def t181014 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t181014_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,10,6,0,4] [11] [] t181014 = true := by
  decide +kernel
def t181013 : CertTree := (.conflictDup 3 6 7 10)
theorem t181013_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,10,6,9,4] [] [] t181013 = true := by
  decide +kernel
def t181012 : CertTree := (.conflictDup 2 5 7 10)
theorem t181012_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,10,6,9,4] [] [] t181012 = true := by
  decide +kernel
def t181011 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181011_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,10,6,9,4] [11] [] t181011 = true := by
  decide +kernel
def t181010 : CertTree := (.branch false t205836 [(2,t205837),(6,t205838)])
theorem t181010_ok : checkTreeNode 11 72 12 [2,3,0,7,1,10,0,6,9,4] [] [] t181010 = true := by
  dsimp only [t181010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205836_ok,t205837_ok,t205838_ok]
  decide +kernel
def t181009 : CertTree := (.conflictDup 5 7 7 10)
theorem t181009_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,9,6,10,4] [] [] t181009 = true := by
  decide +kernel
def t181008 : CertTree := (.conflictDup 1 3 8 10)
theorem t181008_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,9,6,10,4] [] [] t181008 = true := by
  decide +kernel
def t181007 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181007_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,9,6,10,4] [11] [] t181007 = true := by
  decide +kernel
def t181006 : CertTree := (.branch false t205833 [(2,t205834),(8,t205835)])
theorem t181006_ok : checkTreeNode 11 72 12 [2,3,0,7,1,10,9,6,0,4] [] [] t181006 = true := by
  dsimp only [t181006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205833_ok,t205834_ok,t205835_ok]
  decide +kernel
def t181005 : CertTree := (.conflictDup 3 6 7 9)
theorem t181005_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,0,6,11,4] [] [] t181005 = true := by
  decide +kernel
def t181004 : CertTree := (.conflictDup 3 6 6 8)
theorem t181004_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,11,6,0,4] [] [] t181004 = true := by
  decide +kernel
def t181003 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t181003_ok : checkTreeNode 11 72 12 [2,3,11,7,1,9,0,6,0,4] [] [] t181003 = true := by
  decide +kernel
def t181002 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t181002_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,0,6,0,4] [11] [] t181002 = true := by
  decide +kernel
def t181001 : CertTree := (.conflictDup 5 7 7 10)
theorem t181001_ok : checkTreeNode 11 72 12 [2,3,7,0,1,11,8,6,9,4] [] [] t181001 = true := by
  decide +kernel
def t181000 : CertTree := (.conflictDup 2 5 7 10)
theorem t181000_ok : checkTreeNode 11 72 12 [2,3,7,11,1,0,8,6,9,4] [] [] t181000 = true := by
  decide +kernel
def t180999 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t180999_ok : checkTreeNode 11 72 12 [2,3,7,0,1,0,8,6,9,4] [11] [] t180999 = true := by
  decide +kernel
def t180998 : CertTree := (.advance 0 3 t205832)
theorem t180998_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,0,6,11,4] [] [] t180998 = true := by
  dsimp only [t180998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205832_ok]
  decide +kernel
def t180997 : CertTree := (.advance 0 3 t205831)
theorem t180997_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,11,6,0,4] [] [] t180997 = true := by
  dsimp only [t180997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205831_ok]
  decide +kernel
def t180996 : CertTree := (.conflictDup 0 3 3 5)
theorem t180996_ok : checkTreeNode 11 72 12 [2,3,7,11,1,8,0,6,0,4] [] [] t180996 = true := by
  decide +kernel
def t180995 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t180995_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,0,6,0,4] [11] [] t180995 = true := by
  decide +kernel
def t147437 : CertTree := (.branch false t181074 [(3,t181075),(5,t181076)])
theorem t147437_ok : checkTreeNode 11 72 11 [2,3,9,0,1,0,8,7,6,4] [] [] t147437 = true := by
  dsimp only [t147437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181074_ok,t181075_ok,t181076_ok]
  decide +kernel
def t147436 : CertTree := (.branch false t181070 [(2,t181071),(3,t181072),(6,t181073)])
theorem t147436_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,7,6,4] [] [] t147436 = true := by
  dsimp only [t147436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181070_ok,t181071_ok,t181072_ok,t181073_ok]
  decide +kernel
def t147435 : CertTree := (.branch false t181066 [(2,t181067),(5,t181068),(6,t181069)])
theorem t147435_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,7,6,4] [] [] t147435 = true := by
  dsimp only [t147435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181066_ok,t181067_ok,t181068_ok,t181069_ok]
  decide +kernel
def t147434 : CertTree := (.branch false t181062 [(2,t181063),(3,t181064),(7,t181065)])
theorem t147434_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,7,0,6,4] [] [] t147434 = true := by
  dsimp only [t147434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181062_ok,t181063_ok,t181064_ok,t181065_ok]
  decide +kernel
def t147433 : CertTree := (.branch false t181058 [(2,t181059),(5,t181060),(7,t181061)])
theorem t147433_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,7,0,6,4] [] [] t147433 = true := by
  dsimp only [t147433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181058_ok,t181059_ok,t181060_ok,t181061_ok]
  decide +kernel
def t147432 : CertTree := (.advance 1 3 t181057)
theorem t147432_ok : checkTreeNode 11 72 11 [2,3,8,0,1,0,7,9,6,4] [] [] t147432 = true := by
  dsimp only [t147432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181057_ok]
  decide +kernel
def t147431 : CertTree := (.branch false t181053 [(2,t181054),(3,t181055),(6,t181056)])
theorem t147431_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,0,9,6,4] [] [] t147431 = true := by
  dsimp only [t147431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181053_ok,t181054_ok,t181055_ok,t181056_ok]
  decide +kernel
def t147430 : CertTree := (.branch false t181049 [(2,t181050),(3,t181051),(7,t181052)])
theorem t147430_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,9,0,6,4] [] [] t147430 = true := by
  dsimp only [t147430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181049_ok,t181050_ok,t181051_ok,t181052_ok]
  decide +kernel
def t147429 : CertTree := (.branch false t181045 [(3,t181046),(6,t181047),(7,t181048)])
theorem t147429_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,0,6,4] [] [] t147429 = true := by
  dsimp only [t147429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181045_ok,t181046_ok,t181047_ok,t181048_ok]
  decide +kernel
def t147428 : CertTree := (.branch false t181041 [(2,t181042),(5,t181043),(6,t181044)])
theorem t147428_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,0,9,6,4] [] [] t147428 = true := by
  dsimp only [t147428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181041_ok,t181042_ok,t181043_ok,t181044_ok]
  decide +kernel
def t147427 : CertTree := (.branch false t181037 [(2,t181038),(5,t181039),(7,t181040)])
theorem t147427_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,9,0,6,4] [] [] t147427 = true := by
  dsimp only [t147427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181037_ok,t181038_ok,t181039_ok,t181040_ok]
  decide +kernel
def t147426 : CertTree := (.advance 8 10 t181036)
theorem t147426_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,8,6,7,4] [] [] t147426 = true := by
  dsimp only [t147426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181036_ok]
  decide +kernel
def t147425 : CertTree := (.advance 8 10 t181035)
theorem t147425_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,10,6,7,4] [] [] t147425 = true := by
  dsimp only [t147425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181035_ok]
  decide +kernel
def t147424 : CertTree := (.conflictDup 3 5 8 10)
theorem t147424_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,0,6,7,4] [] [] t147424 = true := by
  decide +kernel
def t147423 : CertTree := (.conflictDup 1 3 7 9)
theorem t147423_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,0,6,7,4] [] [] t147423 = true := by
  decide +kernel
def t147422 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t147422_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,6,7,4] [10] [] t147422 = true := by
  decide +kernel
def t147421 : CertTree := (.advance 8 10 t181034)
theorem t147421_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,10,6,7,4] [] [] t147421 = true := by
  dsimp only [t147421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181034_ok]
  decide +kernel
def t147420 : CertTree := (.conflictDup 4 6 8 10)
theorem t147420_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,0,6,7,4] [] [] t147420 = true := by
  decide +kernel
def t147419 : CertTree := (.conflictDup 1 3 7 9)
theorem t147419_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,0,6,7,4] [] [] t147419 = true := by
  decide +kernel
def t147418 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147418_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,6,7,4] [10] [] t147418 = true := by
  decide +kernel
def t147417 : CertTree := (.branch false t181031 [(2,t181032),(5,t181033)])
theorem t147417_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,7,6,8,4] [] [] t147417 = true := by
  dsimp only [t147417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181031_ok,t181032_ok,t181033_ok]
  decide +kernel
def t147416 : CertTree := (.conflictDup 4 7 7 9)
theorem t147416_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,7,6,10,4] [] [] t147416 = true := by
  decide +kernel
def t147415 : CertTree := (.advance 3 5 t181030)
theorem t147415_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,7,6,0,4] [] [] t147415 = true := by
  dsimp only [t147415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181030_ok]
  decide +kernel
def t147414 : CertTree := (.conflictDup 1 3 6 8)
theorem t147414_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,7,6,0,4] [] [] t147414 = true := by
  decide +kernel
def t147413 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147413_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,7,6,0,4] [10] [] t147413 = true := by
  decide +kernel
def t147412 : CertTree := (.branch false t181027 [(2,t181028),(5,t181029)])
theorem t147412_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,7,6,10,4] [] [] t147412 = true := by
  dsimp only [t147412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181027_ok,t181028_ok,t181029_ok]
  decide +kernel
def t147411 : CertTree := (.advance 4 6 t181026)
theorem t147411_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,7,6,0,4] [] [] t147411 = true := by
  dsimp only [t147411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181026_ok]
  decide +kernel
def t147410 : CertTree := (.conflictDup 1 3 6 8)
theorem t147410_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,7,6,0,4] [] [] t147410 = true := by
  decide +kernel
def t147409 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147409_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,7,6,0,4] [10] [] t147409 = true := by
  decide +kernel
def t147408 : CertTree := (.branch false t181023 [(2,t181024),(3,t181025)])
theorem t147408_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,10,6,9,4] [] [] t147408 = true := by
  dsimp only [t147408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181023_ok,t181024_ok,t181025_ok]
  decide +kernel
def t147407 : CertTree := (.advance 3 5 t181022)
theorem t147407_ok : checkTreeNode 11 72 11 [2,3,0,10,1,7,0,6,9,4] [] [] t147407 = true := by
  dsimp only [t147407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181022_ok]
  decide +kernel
def t147406 : CertTree := (.conflictDup 1 3 8 10)
theorem t147406_ok : checkTreeNode 11 72 11 [2,3,10,0,1,7,0,6,9,4] [] [] t147406 = true := by
  decide +kernel
def t147405 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t147405_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,0,6,9,4] [10] [] t147405 = true := by
  decide +kernel
def t147404 : CertTree := (.conflictDup 5 7 7 9)
theorem t147404_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,9,6,10,4] [] [] t147404 = true := by
  decide +kernel
def t147403 : CertTree := (.advance 3 5 t181021)
theorem t147403_ok : checkTreeNode 11 72 11 [2,3,0,10,1,7,9,6,0,4] [] [] t147403 = true := by
  dsimp only [t147403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181021_ok]
  decide +kernel
def t147402 : CertTree := (.conflictDup 0 3 6 8)
theorem t147402_ok : checkTreeNode 11 72 11 [2,3,10,0,1,7,9,6,0,4] [] [] t147402 = true := by
  decide +kernel
def t147401 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147401_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,9,6,0,4] [10] [] t147401 = true := by
  decide +kernel
def t147400 : CertTree := (.branch false t181017 [(2,t181018),(6,t181019),(8,t181020)])
theorem t147400_ok : checkTreeNode 11 72 11 [2,3,0,9,1,7,0,6,0,4] [] [] t147400 = true := by
  dsimp only [t147400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181017_ok,t181018_ok,t181019_ok,t181020_ok]
  decide +kernel
def t147399 : CertTree := (.conflictDup 0 3 8 10)
theorem t147399_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,6,10,4] [] [] t147399 = true := by
  decide +kernel
def t147398 : CertTree := (.branch false t181014 [(3,t181015),(8,t181016)])
theorem t147398_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,10,6,0,4] [] [] t147398 = true := by
  dsimp only [t147398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181014_ok,t181015_ok,t181016_ok]
  decide +kernel
def t147397 : CertTree := (.dual 10 [(1,p 0x2a52504c839841ca),(3,p 0x94a439ce)] [])
theorem t147397_ok : checkTreeNode 11 72 11 [2,3,9,10,1,7,0,6,0,4] [] [] t147397 = true := by
  decide +kernel
def t147396 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147396_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,6,0,4] [10] [] t147396 = true := by
  decide +kernel
def t147395 : CertTree := (.branch false t181011 [(2,t181012),(5,t181013)])
theorem t147395_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,10,6,9,4] [] [] t147395 = true := by
  dsimp only [t147395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181011_ok,t181012_ok,t181013_ok]
  decide +kernel
def t147394 : CertTree := (.advance 4 6 t181010)
theorem t147394_ok : checkTreeNode 11 72 11 [2,3,0,7,1,10,0,6,9,4] [] [] t147394 = true := by
  dsimp only [t147394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181010_ok]
  decide +kernel
def t147393 : CertTree := (.conflictDup 1 3 8 10)
theorem t147393_ok : checkTreeNode 11 72 11 [2,3,10,7,1,0,0,6,9,4] [] [] t147393 = true := by
  decide +kernel
def t147392 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147392_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,0,6,9,4] [10] [] t147392 = true := by
  decide +kernel
def t147391 : CertTree := (.branch false t181007 [(2,t181008),(5,t181009)])
theorem t147391_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,9,6,10,4] [] [] t147391 = true := by
  dsimp only [t147391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181007_ok,t181008_ok,t181009_ok]
  decide +kernel
def t147390 : CertTree := (.advance 4 6 t181006)
theorem t147390_ok : checkTreeNode 11 72 11 [2,3,0,7,1,10,9,6,0,4] [] [] t147390 = true := by
  dsimp only [t147390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181006_ok]
  decide +kernel
def t147389 : CertTree := (.conflictDup 0 3 6 8)
theorem t147389_ok : checkTreeNode 11 72 11 [2,3,10,7,1,0,9,6,0,4] [] [] t147389 = true := by
  decide +kernel
def t147388 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147388_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,9,6,0,4] [10] [] t147388 = true := by
  decide +kernel
def t147387 : CertTree := (.branch false t181002 [(2,t181003),(6,t181004),(8,t181005)])
theorem t147387_ok : checkTreeNode 11 72 11 [2,3,0,7,1,9,0,6,0,4] [] [] t147387 = true := by
  dsimp only [t147387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181002_ok,t181003_ok,t181004_ok,t181005_ok]
  decide +kernel
def t147386 : CertTree := (.branch false t180999 [(3,t181000),(5,t181001)])
theorem t147386_ok : checkTreeNode 11 72 11 [2,3,7,0,1,0,8,6,9,4] [] [] t147386 = true := by
  dsimp only [t147386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180999_ok,t181000_ok,t181001_ok]
  decide +kernel
def t147385 : CertTree := (.branch false t180995 [(3,t180996),(6,t180997),(8,t180998)])
theorem t147385_ok : checkTreeNode 11 72 11 [2,3,7,0,1,8,0,6,0,4] [] [] t147385 = true := by
  dsimp only [t147385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180995_ok,t180996_ok,t180997_ok,t180998_ok]
  decide +kernel
def t108136 : CertTree := (.conflictDup 4 6 8 10)
theorem t108136_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,7,6,4] [] [] t108136 = true := by
  decide +kernel
def t108135 : CertTree := (.conflictDup 3 5 8 10)
theorem t108135_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,7,6,4] [] [] t108135 = true := by
  decide +kernel
def t108134 : CertTree := (.advance 8 10 t147437)
theorem t108134_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,7,6,4] [] [] t108134 = true := by
  dsimp only [t108134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147437_ok]
  decide +kernel
def t108133 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108133_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,7,6,4] [9] [] t108133 = true := by
  decide +kernel
def t108132 : CertTree := (.advance 8 10 t147436)
theorem t108132_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,7,6,4] [] [] t108132 = true := by
  dsimp only [t108132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147436_ok]
  decide +kernel
def t108131 : CertTree := (.advance 8 10 t147435)
theorem t108131_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,7,6,4] [] [] t108131 = true := by
  dsimp only [t108131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147435_ok]
  decide +kernel
def t108130 : CertTree := (.conflictDup 4 6 8 10)
theorem t108130_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,7,8,6,4] [] [] t108130 = true := by
  decide +kernel
def t108129 : CertTree := (.conflictDup 3 5 8 10)
theorem t108129_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,7,8,6,4] [] [] t108129 = true := by
  decide +kernel
def t108128 : CertTree := (.conflictDup 0 3 7 9)
theorem t108128_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,7,8,6,4] [] [] t108128 = true := by
  decide +kernel
def t108127 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108127_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,7,8,6,4] [9] [] t108127 = true := by
  decide +kernel
def t108126 : CertTree := (.advance 8 10 t147434)
theorem t108126_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,7,0,6,4] [] [] t108126 = true := by
  dsimp only [t108126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147434_ok]
  decide +kernel
def t108125 : CertTree := (.advance 8 10 t147433)
theorem t108125_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,7,0,6,4] [] [] t108125 = true := by
  dsimp only [t108125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147433_ok]
  decide +kernel
def t108124 : CertTree := (.advance 8 10 t147432)
theorem t108124_ok : checkTreeNode 11 72 10 [2,3,8,0,1,0,7,9,6,4] [] [] t108124 = true := by
  dsimp only [t108124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147432_ok]
  decide +kernel
def t108123 : CertTree := (.conflictDup 4 6 8 10)
theorem t108123_ok : checkTreeNode 11 72 10 [2,3,8,0,1,9,7,0,6,4] [] [] t108123 = true := by
  decide +kernel
def t108122 : CertTree := (.conflictDup 3 5 8 10)
theorem t108122_ok : checkTreeNode 11 72 10 [2,3,8,9,1,0,7,0,6,4] [] [] t108122 = true := by
  decide +kernel
def t108121 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t108121_ok : checkTreeNode 11 72 10 [2,3,8,0,1,0,7,0,6,4] [9] [] t108121 = true := by
  decide +kernel
def t108120 : CertTree := (.advance 8 10 t147431)
theorem t108120_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,9,6,4] [] [] t108120 = true := by
  dsimp only [t108120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147431_ok]
  decide +kernel
def t108119 : CertTree := (.advance 8 10 t147430)
theorem t108119_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,9,0,6,4] [] [] t108119 = true := by
  dsimp only [t108119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147430_ok]
  decide +kernel
def t108118 : CertTree := (.conflictDup 3 5 8 10)
theorem t108118_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,0,0,6,4] [] [] t108118 = true := by
  decide +kernel
def t108117 : CertTree := (.advance 8 10 t147429)
theorem t108117_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,0,0,6,4] [] [] t108117 = true := by
  dsimp only [t108117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147429_ok]
  decide +kernel
def t108116 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t108116_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,0,6,4] [9] [] t108116 = true := by
  decide +kernel
def t108115 : CertTree := (.advance 8 10 t147428)
theorem t108115_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,9,6,4] [] [] t108115 = true := by
  dsimp only [t108115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147428_ok]
  decide +kernel
def t108114 : CertTree := (.advance 8 10 t147427)
theorem t108114_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,9,0,6,4] [] [] t108114 = true := by
  dsimp only [t108114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147427_ok]
  decide +kernel
def t108113 : CertTree := (.conflictDup 4 6 8 10)
theorem t108113_ok : checkTreeNode 11 72 10 [2,3,0,7,1,9,0,0,6,4] [] [] t108113 = true := by
  decide +kernel
def t108112 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108112_ok : checkTreeNode 11 72 10 [2,3,9,7,1,0,0,0,6,4] [] [] t108112 = true := by
  decide +kernel
def t108111 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t108111_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,0,6,4] [9] [] t108111 = true := by
  decide +kernel
def t108110 : CertTree := (.conflictDup 5 7 7 10)
theorem t108110_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,6,7,4] [] [] t108110 = true := by
  decide +kernel
def t108109 : CertTree := (.advance 3 5 t147426)
theorem t108109_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,6,7,4] [] [] t108109 = true := by
  dsimp only [t108109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147426_ok]
  decide +kernel
def t108108 : CertTree := (.conflictDup 0 3 6 8)
theorem t108108_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,6,7,4] [] [] t108108 = true := by
  decide +kernel
def t108107 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108107_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,6,7,4] [9] [] t108107 = true := by
  decide +kernel
def t108106 : CertTree := (.branch false t147422 [(2,t147423),(3,t147424),(6,t147425)])
theorem t108106_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,6,7,4] [] [] t108106 = true := by
  dsimp only [t108106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147422_ok,t147423_ok,t147424_ok,t147425_ok]
  decide +kernel
def t108105 : CertTree := (.branch false t147418 [(2,t147419),(5,t147420),(6,t147421)])
theorem t108105_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,6,7,4] [] [] t108105 = true := by
  dsimp only [t108105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147418_ok,t147419_ok,t147420_ok,t147421_ok]
  decide +kernel
def t108104 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t108104_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,7,6,8,4] [] [] t108104 = true := by
  decide +kernel
def t108103 : CertTree := (.advance 3 5 t147417)
theorem t108103_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,7,6,8,4] [] [] t108103 = true := by
  dsimp only [t108103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147417_ok]
  decide +kernel
def t108102 : CertTree := (.conflictDup 1 3 8 10)
theorem t108102_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,7,6,8,4] [] [] t108102 = true := by
  decide +kernel
def t108101 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108101_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,7,6,8,4] [9] [] t108101 = true := by
  decide +kernel
def t108100 : CertTree := (.branch false t147413 [(2,t147414),(3,t147415),(8,t147416)])
theorem t108100_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,7,6,0,4] [] [] t108100 = true := by
  dsimp only [t108100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147413_ok,t147414_ok,t147415_ok,t147416_ok]
  decide +kernel
def t108099 : CertTree := (.branch false t147409 [(2,t147410),(5,t147411),(8,t147412)])
theorem t108099_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,7,6,0,4] [] [] t108099 = true := by
  dsimp only [t108099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147409_ok,t147410_ok,t147411_ok,t147412_ok]
  decide +kernel
def t108098 : CertTree := (.branch false t147405 [(2,t147406),(3,t147407),(6,t147408)])
theorem t108098_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,6,9,4] [] [] t108098 = true := by
  dsimp only [t108098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147405_ok,t147406_ok,t147407_ok,t147408_ok]
  decide +kernel
def t108097 : CertTree := (.branch false t147401 [(2,t147402),(3,t147403),(8,t147404)])
theorem t108097_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,9,6,0,4] [] [] t108097 = true := by
  dsimp only [t108097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147401_ok,t147402_ok,t147403_ok,t147404_ok]
  decide +kernel
def t108096 : CertTree := (.advance 3 5 t147400)
theorem t108096_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,0,6,0,4] [] [] t108096 = true := by
  dsimp only [t108096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147400_ok]
  decide +kernel
def t108095 : CertTree := (.branch false t147396 [(3,t147397),(6,t147398),(8,t147399)])
theorem t108095_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,0,6,0,4] [] [] t108095 = true := by
  dsimp only [t108095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147396_ok,t147397_ok,t147398_ok,t147399_ok]
  decide +kernel
def t108094 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t108094_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,6,0,4] [9] [] t108094 = true := by
  decide +kernel
def t108093 : CertTree := (.branch false t147392 [(2,t147393),(5,t147394),(6,t147395)])
theorem t108093_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,6,9,4] [] [] t108093 = true := by
  dsimp only [t108093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147392_ok,t147393_ok,t147394_ok,t147395_ok]
  decide +kernel
def t108092 : CertTree := (.branch false t147388 [(2,t147389),(5,t147390),(8,t147391)])
theorem t108092_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,9,6,0,4] [] [] t108092 = true := by
  dsimp only [t108092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147388_ok,t147389_ok,t147390_ok,t147391_ok]
  decide +kernel
def t108091 : CertTree := (.advance 4 6 t147387)
theorem t108091_ok : checkTreeNode 11 72 10 [2,3,0,7,1,9,0,6,0,4] [] [] t108091 = true := by
  dsimp only [t108091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147387_ok]
  decide +kernel
def t108090 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x318c)] [])
theorem t108090_ok : checkTreeNode 11 72 10 [2,3,9,7,1,0,0,6,0,4] [] [] t108090 = true := by
  decide +kernel
def t108089 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t108089_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,6,0,4] [9] [] t108089 = true := by
  decide +kernel
def t108088 : CertTree := (.advance 1 3 t147386)
theorem t108088_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,8,6,9,4] [] [] t108088 = true := by
  dsimp only [t108088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147386_ok]
  decide +kernel
def t108087 : CertTree := (.conflictDup 1 3 4 6)
theorem t108087_ok : checkTreeNode 11 72 10 [2,3,7,0,1,9,8,6,0,4] [] [] t108087 = true := by
  decide +kernel
def t108086 : CertTree := (.conflictDup 1 3 3 5)
theorem t108086_ok : checkTreeNode 11 72 10 [2,3,7,9,1,0,8,6,0,4] [] [] t108086 = true := by
  decide +kernel
def t108085 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108085_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,8,6,0,4] [9] [] t108085 = true := by
  decide +kernel
def t108084 : CertTree := (.advance 1 3 t147385)
theorem t108084_ok : checkTreeNode 11 72 10 [2,3,7,0,1,8,0,6,0,4] [] [] t108084 = true := by
  dsimp only [t108084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147385_ok]
  decide +kernel
def t68637 : CertTree := (.branch false t108133 [(2,t108134),(3,t108135),(5,t108136)])
theorem t68637_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,7,6,4] [] [] t68637 = true := by
  dsimp only [t68637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108133_ok,t108134_ok,t108135_ok,t108136_ok]
  decide +kernel
def t68636 : CertTree := (.advance 4 6 t108132)
theorem t68636_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,7,6,4] [] [] t68636 = true := by
  dsimp only [t68636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108132_ok]
  decide +kernel
def t68635 : CertTree := (.advance 3 5 t108131)
theorem t68635_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,7,6,4] [] [] t68635 = true := by
  dsimp only [t68635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108131_ok]
  decide +kernel
def t68634 : CertTree := (.conflictDup 0 3 7 9)
theorem t68634_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,7,6,4] [] [] t68634 = true := by
  decide +kernel
def t68633 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t68633_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,7,6,4] [8] [] t68633 = true := by
  decide +kernel
def t68632 : CertTree := (.branch false t108127 [(2,t108128),(3,t108129),(5,t108130)])
theorem t68632_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,8,6,4] [] [] t68632 = true := by
  dsimp only [t68632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108127_ok,t108128_ok,t108129_ok,t108130_ok]
  decide +kernel
def t68631 : CertTree := (.advance 4 6 t108126)
theorem t68631_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,7,0,6,4] [] [] t68631 = true := by
  dsimp only [t68631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108126_ok]
  decide +kernel
def t68630 : CertTree := (.advance 3 5 t108125)
theorem t68630_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,7,0,6,4] [] [] t68630 = true := by
  dsimp only [t68630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108125_ok]
  decide +kernel
def t68629 : CertTree := (.branch false t108121 [(3,t108122),(5,t108123),(7,t108124)])
theorem t68629_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,7,0,6,4] [] [] t68629 = true := by
  dsimp only [t68629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108121_ok,t108122_ok,t108123_ok,t108124_ok]
  decide +kernel
def t68628 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t68628_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,0,6,4] [8] [] t68628 = true := by
  decide +kernel
def t68627 : CertTree := (.branch false t108116 [(2,t108117),(3,t108118),(6,t108119),(7,t108120)])
theorem t68627_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,0,0,6,4] [] [] t68627 = true := by
  dsimp only [t68627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108116_ok,t108117_ok,t108118_ok,t108119_ok,t108120_ok]
  decide +kernel
def t68626 : CertTree := (.branch false t108111 [(2,t108112),(5,t108113),(6,t108114),(7,t108115)])
theorem t68626_ok : checkTreeNode 11 72 9 [2,3,0,7,1,0,0,0,6,4] [] [] t68626 = true := by
  dsimp only [t68626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108111_ok,t108112_ok,t108113_ok,t108114_ok,t108115_ok]
  decide +kernel
def t68625 : CertTree := (.branch false t108107 [(2,t108108),(3,t108109),(5,t108110)])
theorem t68625_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,6,7,4] [] [] t68625 = true := by
  dsimp only [t68625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108107_ok,t108108_ok,t108109_ok,t108110_ok]
  decide +kernel
def t68624 : CertTree := (.advance 4 6 t108106)
theorem t68624_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,6,7,4] [] [] t68624 = true := by
  dsimp only [t68624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108106_ok]
  decide +kernel
def t68623 : CertTree := (.advance 3 5 t108105)
theorem t68623_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,6,7,4] [] [] t68623 = true := by
  dsimp only [t68623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108105_ok]
  decide +kernel
def t68622 : CertTree := (.conflictDup 1 3 8 10)
theorem t68622_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,6,7,4] [] [] t68622 = true := by
  decide +kernel
def t68621 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68621_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,6,7,4] [8] [] t68621 = true := by
  decide +kernel
def t68620 : CertTree := (.branch false t108101 [(2,t108102),(3,t108103),(5,t108104)])
theorem t68620_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,6,8,4] [] [] t68620 = true := by
  dsimp only [t68620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108101_ok,t108102_ok,t108103_ok,t108104_ok]
  decide +kernel
def t68619 : CertTree := (.advance 4 6 t108100)
theorem t68619_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,7,6,0,4] [] [] t68619 = true := by
  dsimp only [t68619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108100_ok]
  decide +kernel
def t68618 : CertTree := (.advance 3 5 t108099)
theorem t68618_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,7,6,0,4] [] [] t68618 = true := by
  dsimp only [t68618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108099_ok]
  decide +kernel
def t68617 : CertTree := (.conflictDup 0 3 6 8)
theorem t68617_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,7,6,0,4] [] [] t68617 = true := by
  decide +kernel
def t68616 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68616_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,6,0,4] [8] [] t68616 = true := by
  decide +kernel
def t68615 : CertTree := (.branch false t108094 [(2,t108095),(3,t108096),(6,t108097),(8,t108098)])
theorem t68615_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,0,6,0,4] [] [] t68615 = true := by
  dsimp only [t68615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108094_ok,t108095_ok,t108096_ok,t108097_ok,t108098_ok]
  decide +kernel
def t68614 : CertTree := (.branch false t108089 [(2,t108090),(5,t108091),(6,t108092),(8,t108093)])
theorem t68614_ok : checkTreeNode 11 72 9 [2,3,0,7,1,0,0,6,0,4] [] [] t68614 = true := by
  dsimp only [t68614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108089_ok,t108090_ok,t108091_ok,t108092_ok,t108093_ok]
  decide +kernel
def t68613 : CertTree := (.conflictDup 0 3 8 10)
theorem t68613_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,0,6,8,4] [] [] t68613 = true := by
  decide +kernel
def t68612 : CertTree := (.branch false t108085 [(3,t108086),(5,t108087),(8,t108088)])
theorem t68612_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,8,6,0,4] [] [] t68612 = true := by
  dsimp only [t68612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108085_ok,t108086_ok,t108087_ok,t108088_ok]
  decide +kernel
def t68611 : CertTree := (.advance 4 6 t108084)
theorem t68611_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,0,6,0,4] [] [] t68611 = true := by
  dsimp only [t68611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108084_ok]
  decide +kernel
def t68610 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68610_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,0,6,0,4] [] [] t68610 = true := by
  decide +kernel
def t68609 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68609_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,0,6,0,4] [8] [] t68609 = true := by
  decide +kernel
def t36923 : CertTree := (.branch false t68633 [(2,t68634),(3,t68635),(5,t68636),(6,t68637)])
theorem t36923_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,7,6,4] [] [] t36923 = true := by
  dsimp only [t36923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68633_ok,t68634_ok,t68635_ok,t68636_ok,t68637_ok]
  decide +kernel
def t36922 : CertTree := (.branch false t68628 [(2,t68629),(3,t68630),(5,t68631),(7,t68632)])
theorem t36922_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,0,6,4] [] [] t36922 = true := by
  dsimp only [t36922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68628_ok,t68629_ok,t68630_ok,t68631_ok,t68632_ok]
  decide +kernel
def t36921 : CertTree := (.advance 4 6 t68627)
theorem t36921_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,0,6,4] [] [] t36921 = true := by
  dsimp only [t36921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68627_ok]
  decide +kernel
def t36920 : CertTree := (.advance 3 5 t68626)
theorem t36920_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,0,6,4] [] [] t36920 = true := by
  dsimp only [t36920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68626_ok]
  decide +kernel
def t36919 : CertTree := (.conflictDup 1 3 8 10)
theorem t36919_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,0,6,4] [] [] t36919 = true := by
  decide +kernel
def t36918 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t36918_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,0,6,4] [7] [] t36918 = true := by
  decide +kernel
def t36917 : CertTree := (.branch false t68621 [(2,t68622),(3,t68623),(5,t68624),(6,t68625)])
theorem t36917_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,6,7,4] [] [] t36917 = true := by
  dsimp only [t36917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68621_ok,t68622_ok,t68623_ok,t68624_ok,t68625_ok]
  decide +kernel
def t36916 : CertTree := (.branch false t68616 [(2,t68617),(3,t68618),(5,t68619),(8,t68620)])
theorem t36916_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,6,0,4] [] [] t36916 = true := by
  dsimp only [t36916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68616_ok,t68617_ok,t68618_ok,t68619_ok,t68620_ok]
  decide +kernel
def t36915 : CertTree := (.advance 4 6 t68615)
theorem t36915_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,6,0,4] [] [] t36915 = true := by
  dsimp only [t36915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68615_ok]
  decide +kernel
def t36914 : CertTree := (.advance 3 5 t68614)
theorem t36914_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,6,0,4] [] [] t36914 = true := by
  dsimp only [t36914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68614_ok]
  decide +kernel
def t36913 : CertTree := (.branch false t68609 [(3,t68610),(5,t68611),(6,t68612),(8,t68613)])
theorem t36913_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,6,0,4] [] [] t36913 = true := by
  dsimp only [t36913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68609_ok,t68610_ok,t68611_ok,t68612_ok,t68613_ok]
  decide +kernel
def t36912 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t36912_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,6,0,4] [7] [] t36912 = true := by
  decide +kernel
def t17662 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17662_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,0,0,4] [6] [] t17662 = true := by
  decide +kernel
def t17185 : CertTree := (.branch false t36918 [(2,t36919),(3,t36920),(5,t36921),(6,t36922),(7,t36923)])
theorem t17185_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,0,6,4] [] [] t17185 = true := by
  dsimp only [t17185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36918_ok,t36919_ok,t36920_ok,t36921_ok,t36922_ok,t36923_ok]
  decide +kernel
def t17184 : CertTree := (.branch false t36912 [(2,t36913),(3,t36914),(5,t36915),(6,t36916),(8,t36917)])
theorem t17184_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,6,0,4] [] [] t17184 = true := by
  dsimp only [t17184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36912_ok,t36913_ok,t36914_ok,t36915_ok,t36916_ok,t36917_ok]
  decide +kernel
end Pure11L72
