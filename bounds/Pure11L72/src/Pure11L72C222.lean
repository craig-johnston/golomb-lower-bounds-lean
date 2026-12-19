import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227851 : CertTree := (.conflictDup 2 5 6 10)
theorem t227851_ok : checkTreeNode 11 72 16 [7,1,10,13,3,9,5,15,4,2] [] [] t227851 = true := by
  decide +kernel
def t227850 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227850_ok : checkTreeNode 11 72 16 [7,1,10,13,3,9,5,0,4,2] [15] [] t227850 = true := by
  decide +kernel
def t224617 : CertTree := (.branch false t227850 [(7,t227851)])
theorem t224617_ok : checkTreeNode 11 72 15 [7,1,10,13,3,9,5,0,4,2] [] [] t224617 = true := by
  dsimp only [t224617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227850_ok,t227851_ok]
  decide +kernel
def t217240 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t217240_ok : checkTreeNode 11 72 14 [8,1,0,11,3,7,5,13,4,2] [] [] t217240 = true := by
  decide +kernel
def t217239 : CertTree := (.conflictDup 1 3 3 5)
theorem t217239_ok : checkTreeNode 11 72 14 [8,1,13,11,3,7,5,0,4,2] [] [] t217239 = true := by
  decide +kernel
def t217238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217238_ok : checkTreeNode 11 72 14 [8,1,0,11,3,7,5,0,4,2] [13] [] t217238 = true := by
  decide +kernel
def t217237 : CertTree := (.conflictDup 4 7 7 9)
theorem t217237_ok : checkTreeNode 11 72 14 [10,1,7,0,3,9,5,13,4,2] [] [] t217237 = true := by
  decide +kernel
def t217236 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t217236_ok : checkTreeNode 11 72 14 [10,1,7,13,3,9,5,0,4,2] [] [] t217236 = true := by
  decide +kernel
def t217235 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217235_ok : checkTreeNode 11 72 14 [10,1,7,0,3,9,5,0,4,2] [13] [] t217235 = true := by
  decide +kernel
def t217234 : CertTree := (.conflictDup 4 7 7 9)
theorem t217234_ok : checkTreeNode 11 72 14 [7,1,10,0,3,9,5,13,4,2] [] [] t217234 = true := by
  decide +kernel
def t217233 : CertTree := (.advance 5 7 t224617)
theorem t217233_ok : checkTreeNode 11 72 14 [7,1,10,13,3,9,5,0,4,2] [] [] t217233 = true := by
  dsimp only [t217233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224617_ok]
  decide +kernel
def t217232 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217232_ok : checkTreeNode 11 72 14 [7,1,10,0,3,9,5,0,4,2] [13] [] t217232 = true := by
  decide +kernel
def t217231 : CertTree := (.conflictDup 2 4 7 10)
theorem t217231_ok : checkTreeNode 11 72 14 [7,1,10,9,3,0,5,13,4,2] [] [] t217231 = true := by
  decide +kernel
def t217230 : CertTree := (.conflictDup 0 3 5 7)
theorem t217230_ok : checkTreeNode 11 72 14 [7,1,10,9,3,13,5,0,4,2] [] [] t217230 = true := by
  decide +kernel
def t217229 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217229_ok : checkTreeNode 11 72 14 [7,1,10,9,3,0,5,0,4,2] [13] [] t217229 = true := by
  decide +kernel
def t217228 : CertTree := (.conflictDup 4 7 7 10)
theorem t217228_ok : checkTreeNode 11 72 14 [7,1,9,12,3,11,5,13,4,2] [] [] t217228 = true := by
  decide +kernel
def t217227 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217227_ok : checkTreeNode 11 72 14 [7,1,9,12,3,11,5,0,4,2] [13] [] t217227 = true := by
  decide +kernel
def t202307 : CertTree := (.branch false t217238 [(2,t217239),(7,t217240)])
theorem t202307_ok : checkTreeNode 11 72 13 [8,1,0,11,3,7,5,0,4,2] [] [] t202307 = true := by
  dsimp only [t202307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217238_ok,t217239_ok,t217240_ok]
  decide +kernel
def t202306 : CertTree := (.conflictDup 5 7 7 10)
theorem t202306_ok : checkTreeNode 11 72 13 [8,1,0,7,3,12,5,11,4,2] [] [] t202306 = true := by
  decide +kernel
def t202305 : CertTree := (.conflictDup 2 5 6 10)
theorem t202305_ok : checkTreeNode 11 72 13 [8,1,12,7,3,0,5,11,4,2] [] [] t202305 = true := by
  decide +kernel
def t202304 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202304_ok : checkTreeNode 11 72 13 [8,1,0,7,3,0,5,11,4,2] [12] [] t202304 = true := by
  decide +kernel
def t202303 : CertTree := (.conflictDup 5 7 7 9)
theorem t202303_ok : checkTreeNode 11 72 13 [8,1,0,7,3,11,5,12,4,2] [] [] t202303 = true := by
  decide +kernel
def t202302 : CertTree := (.conflictDup 2 4 4 7)
theorem t202302_ok : checkTreeNode 11 72 13 [8,1,12,7,3,11,5,0,4,2] [] [] t202302 = true := by
  decide +kernel
def t202301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202301_ok : checkTreeNode 11 72 13 [8,1,0,7,3,11,5,0,4,2] [12] [] t202301 = true := by
  decide +kernel
def t202300 : CertTree := (.branch false t217235 [(3,t217236),(7,t217237)])
theorem t202300_ok : checkTreeNode 11 72 13 [10,1,7,0,3,9,5,0,4,2] [] [] t202300 = true := by
  dsimp only [t202300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217235_ok,t217236_ok,t217237_ok]
  decide +kernel
def t202299 : CertTree := (.conflictDup 5 7 7 9)
theorem t202299_ok : checkTreeNode 11 72 13 [9,1,7,0,3,11,5,12,4,2] [] [] t202299 = true := by
  decide +kernel
def t202298 : CertTree := (.conflictDup 2 4 4 7)
theorem t202298_ok : checkTreeNode 11 72 13 [9,1,7,12,3,11,5,0,4,2] [] [] t202298 = true := by
  decide +kernel
def t202297 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202297_ok : checkTreeNode 11 72 13 [9,1,7,0,3,11,5,0,4,2] [12] [] t202297 = true := by
  decide +kernel
def t202296 : CertTree := (.branch false t217232 [(3,t217233),(7,t217234)])
theorem t202296_ok : checkTreeNode 11 72 13 [7,1,10,0,3,9,5,0,4,2] [] [] t202296 = true := by
  dsimp only [t202296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217232_ok,t217233_ok,t217234_ok]
  decide +kernel
def t202295 : CertTree := (.branch false t217229 [(5,t217230),(7,t217231)])
theorem t202295_ok : checkTreeNode 11 72 13 [7,1,10,9,3,0,5,0,4,2] [] [] t202295 = true := by
  dsimp only [t202295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217229_ok,t217230_ok,t217231_ok]
  decide +kernel
def t202294 : CertTree := (.conflictDup 5 7 7 9)
theorem t202294_ok : checkTreeNode 11 72 13 [7,1,9,0,3,11,5,12,4,2] [] [] t202294 = true := by
  decide +kernel
def t202293 : CertTree := (.branch false t217227 [(7,t217228)])
theorem t202293_ok : checkTreeNode 11 72 13 [7,1,9,12,3,11,5,0,4,2] [] [] t202293 = true := by
  dsimp only [t202293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217227_ok,t217228_ok]
  decide +kernel
def t202292 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202292_ok : checkTreeNode 11 72 13 [7,1,9,0,3,11,5,0,4,2] [12] [] t202292 = true := by
  decide +kernel
def t202291 : CertTree := (.conflictDup 2 5 6 10)
theorem t202291_ok : checkTreeNode 11 72 13 [7,1,9,11,3,0,5,12,4,2] [] [] t202291 = true := by
  decide +kernel
def t202290 : CertTree := (.conflictDup 0 3 5 7)
theorem t202290_ok : checkTreeNode 11 72 13 [7,1,9,11,3,12,5,0,4,2] [] [] t202290 = true := by
  decide +kernel
def t202289 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202289_ok : checkTreeNode 11 72 13 [7,1,9,11,3,0,5,0,4,2] [12] [] t202289 = true := by
  decide +kernel
def t202288 : CertTree := (.conflictDup 4 6 7 9)
theorem t202288_ok : checkTreeNode 11 72 13 [9,1,0,5,3,12,7,11,4,2] [] [] t202288 = true := by
  decide +kernel
def t202287 : CertTree := (.conflictDup 2 4 7 10)
theorem t202287_ok : checkTreeNode 11 72 13 [9,1,12,5,3,0,7,11,4,2] [] [] t202287 = true := by
  decide +kernel
def t202286 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202286_ok : checkTreeNode 11 72 13 [9,1,0,5,3,0,7,11,4,2] [12] [] t202286 = true := by
  decide +kernel
def t202285 : CertTree := (.conflictDup 5 7 7 10)
theorem t202285_ok : checkTreeNode 11 72 13 [9,1,0,5,3,11,7,12,4,2] [] [] t202285 = true := by
  decide +kernel
def t202284 : CertTree := (.conflictDup 1 4 5 7)
theorem t202284_ok : checkTreeNode 11 72 13 [9,1,12,5,3,11,7,0,4,2] [] [] t202284 = true := by
  decide +kernel
def t202283 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202283_ok : checkTreeNode 11 72 13 [9,1,0,5,3,11,7,0,4,2] [12] [] t202283 = true := by
  decide +kernel
def t176070 : CertTree := (.conflictDup 0 3 8 10)
theorem t176070_ok : checkTreeNode 11 72 12 [8,1,4,0,7,3,0,6,11,2] [] [] t176070 = true := by
  decide +kernel
def t176069 : CertTree := (.dual 4 [(1,p 0x2a52502c420c2104)] [])
theorem t176069_ok : checkTreeNode 11 72 12 [8,1,4,0,7,3,11,6,0,2] [] [] t176069 = true := by
  decide +kernel
def t176068 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t176068_ok : checkTreeNode 11 72 12 [8,1,4,11,7,3,0,6,0,2] [] [] t176068 = true := by
  decide +kernel
def t176067 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176067_ok : checkTreeNode 11 72 12 [8,1,4,0,7,3,0,6,0,2] [11] [] t176067 = true := by
  decide +kernel
def t175940 : CertTree := (.conflictDup 4 7 7 9)
theorem t175940_ok : checkTreeNode 11 72 12 [8,1,0,0,3,7,5,11,4,2] [] [] t175940 = true := by
  decide +kernel
def t175939 : CertTree := (.advance 5 7 t202307)
theorem t175939_ok : checkTreeNode 11 72 12 [8,1,0,11,3,7,5,0,4,2] [] [] t175939 = true := by
  dsimp only [t175939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202307_ok]
  decide +kernel
def t175938 : CertTree := (.conflictDup 1 3 5 7)
theorem t175938_ok : checkTreeNode 11 72 12 [8,1,11,0,3,7,5,0,4,2] [] [] t175938 = true := by
  decide +kernel
def t175937 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t175937_ok : checkTreeNode 11 72 12 [8,1,0,0,3,7,5,0,4,2] [11] [] t175937 = true := by
  decide +kernel
def t175936 : CertTree := (.branch false t202304 [(2,t202305),(5,t202306)])
theorem t175936_ok : checkTreeNode 11 72 12 [8,1,0,7,3,0,5,11,4,2] [] [] t175936 = true := by
  dsimp only [t175936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202304_ok,t202305_ok,t202306_ok]
  decide +kernel
def t175935 : CertTree := (.branch false t202301 [(2,t202302),(7,t202303)])
theorem t175935_ok : checkTreeNode 11 72 12 [8,1,0,7,3,11,5,0,4,2] [] [] t175935 = true := by
  dsimp only [t175935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202301_ok,t202302_ok,t202303_ok]
  decide +kernel
def t175934 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175934_ok : checkTreeNode 11 72 12 [8,1,11,7,3,0,5,0,4,2] [] [] t175934 = true := by
  decide +kernel
def t175933 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175933_ok : checkTreeNode 11 72 12 [8,1,0,7,3,0,5,0,4,2] [11] [] t175933 = true := by
  decide +kernel
def t175932 : CertTree := (.advance 4 6 t202300)
theorem t175932_ok : checkTreeNode 11 72 12 [10,1,7,0,3,9,5,0,4,2] [] [] t175932 = true := by
  dsimp only [t175932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202300_ok]
  decide +kernel
def t175931 : CertTree := (.conflictDup 0 3 7 10)
theorem t175931_ok : checkTreeNode 11 72 12 [9,1,7,0,3,0,5,11,4,2] [] [] t175931 = true := by
  decide +kernel
def t175930 : CertTree := (.branch false t202297 [(3,t202298),(7,t202299)])
theorem t175930_ok : checkTreeNode 11 72 12 [9,1,7,0,3,11,5,0,4,2] [] [] t175930 = true := by
  dsimp only [t175930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202297_ok,t202298_ok,t202299_ok]
  decide +kernel
def t175929 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t175929_ok : checkTreeNode 11 72 12 [9,1,7,11,3,0,5,0,4,2] [] [] t175929 = true := by
  decide +kernel
def t175928 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t175928_ok : checkTreeNode 11 72 12 [9,1,7,0,3,0,5,0,4,2] [11] [] t175928 = true := by
  decide +kernel
def t175927 : CertTree := (.conflictDup 4 7 7 10)
theorem t175927_ok : checkTreeNode 11 72 12 [7,1,0,10,3,9,5,11,4,2] [] [] t175927 = true := by
  decide +kernel
def t175926 : CertTree := (.conflictDup 1 3 4 6)
theorem t175926_ok : checkTreeNode 11 72 12 [7,1,11,10,3,9,5,0,4,2] [] [] t175926 = true := by
  decide +kernel
def t175925 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175925_ok : checkTreeNode 11 72 12 [7,1,0,10,3,9,5,0,4,2] [11] [] t175925 = true := by
  decide +kernel
def t175924 : CertTree := (.advance 4 6 t202296)
theorem t175924_ok : checkTreeNode 11 72 12 [7,1,10,0,3,9,5,0,4,2] [] [] t175924 = true := by
  dsimp only [t175924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202296_ok]
  decide +kernel
def t175923 : CertTree := (.conflictDup 5 7 7 10)
theorem t175923_ok : checkTreeNode 11 72 12 [7,1,0,9,3,11,5,10,4,2] [] [] t175923 = true := by
  decide +kernel
def t175922 : CertTree := (.conflictDup 1 4 6 10)
theorem t175922_ok : checkTreeNode 11 72 12 [7,1,11,9,3,0,5,10,4,2] [] [] t175922 = true := by
  decide +kernel
def t175921 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175921_ok : checkTreeNode 11 72 12 [7,1,0,9,3,0,5,10,4,2] [11] [] t175921 = true := by
  decide +kernel
def t175920 : CertTree := (.conflictDup 5 7 7 9)
theorem t175920_ok : checkTreeNode 11 72 12 [7,1,0,9,3,10,5,11,4,2] [] [] t175920 = true := by
  decide +kernel
def t175919 : CertTree := (.conflictDup 1 3 3 5)
theorem t175919_ok : checkTreeNode 11 72 12 [7,1,11,9,3,10,5,0,4,2] [] [] t175919 = true := by
  decide +kernel
def t175918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175918_ok : checkTreeNode 11 72 12 [7,1,0,9,3,10,5,0,4,2] [11] [] t175918 = true := by
  decide +kernel
def t175917 : CertTree := (.advance 3 5 t202295)
theorem t175917_ok : checkTreeNode 11 72 12 [7,1,10,9,3,0,5,0,4,2] [] [] t175917 = true := by
  dsimp only [t175917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202295_ok]
  decide +kernel
def t175916 : CertTree := (.conflictDup 0 3 7 10)
theorem t175916_ok : checkTreeNode 11 72 12 [7,1,9,0,3,0,5,11,4,2] [] [] t175916 = true := by
  decide +kernel
def t175915 : CertTree := (.branch false t202292 [(3,t202293),(7,t202294)])
theorem t175915_ok : checkTreeNode 11 72 12 [7,1,9,0,3,11,5,0,4,2] [] [] t175915 = true := by
  dsimp only [t175915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202292_ok,t202293_ok,t202294_ok]
  decide +kernel
def t175914 : CertTree := (.branch false t202289 [(5,t202290),(7,t202291)])
theorem t175914_ok : checkTreeNode 11 72 12 [7,1,9,11,3,0,5,0,4,2] [] [] t175914 = true := by
  dsimp only [t175914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202289_ok,t202290_ok,t202291_ok]
  decide +kernel
def t175913 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t175913_ok : checkTreeNode 11 72 12 [7,1,9,0,3,0,5,0,4,2] [11] [] t175913 = true := by
  decide +kernel
def t175912 : CertTree := (.branch false t202286 [(2,t202287),(5,t202288)])
theorem t175912_ok : checkTreeNode 11 72 12 [9,1,0,5,3,0,7,11,4,2] [] [] t175912 = true := by
  dsimp only [t175912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202286_ok,t202287_ok,t202288_ok]
  decide +kernel
def t175911 : CertTree := (.branch false t202283 [(2,t202284),(7,t202285)])
theorem t175911_ok : checkTreeNode 11 72 12 [9,1,0,5,3,11,7,0,4,2] [] [] t175911 = true := by
  dsimp only [t175911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202283_ok,t202284_ok,t202285_ok]
  decide +kernel
def t175910 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175910_ok : checkTreeNode 11 72 12 [9,1,11,5,3,0,7,0,4,2] [] [] t175910 = true := by
  decide +kernel
def t175909 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175909_ok : checkTreeNode 11 72 12 [9,1,0,5,3,0,7,0,4,2] [11] [] t175909 = true := by
  decide +kernel
def t141568 : CertTree := (.branch false t176067 [(3,t176068),(6,t176069),(8,t176070)])
theorem t141568_ok : checkTreeNode 11 72 11 [8,1,4,0,7,3,0,6,0,2] [] [] t141568 = true := by
  dsimp only [t141568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176067_ok,t176068_ok,t176069_ok,t176070_ok]
  decide +kernel
def t141567 : CertTree := (.conflictDup 4 6 8 10)
theorem t141567_ok : checkTreeNode 11 72 11 [6,1,4,0,9,3,0,8,10,2] [] [] t141567 = true := by
  decide +kernel
def t141566 : CertTree := (.dual 4 [(1,p 0x525224420c2104),(1,p 0xa4a42108)] [])
theorem t141566_ok : checkTreeNode 11 72 11 [6,1,4,0,9,3,10,8,0,2] [] [] t141566 = true := by
  decide +kernel
def t141565 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t141565_ok : checkTreeNode 11 72 11 [6,1,4,10,9,3,0,8,0,2] [] [] t141565 = true := by
  decide +kernel
def t141564 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141564_ok : checkTreeNode 11 72 11 [6,1,4,0,9,3,0,8,0,2] [10] [] t141564 = true := by
  decide +kernel
def t141431 : CertTree := (.branch false t175937 [(2,t175938),(3,t175939),(7,t175940)])
theorem t141431_ok : checkTreeNode 11 72 11 [8,1,0,0,3,7,5,0,4,2] [] [] t141431 = true := by
  dsimp only [t141431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175937_ok,t175938_ok,t175939_ok,t175940_ok]
  decide +kernel
def t141430 : CertTree := (.branch false t175933 [(2,t175934),(5,t175935),(7,t175936)])
theorem t141430_ok : checkTreeNode 11 72 11 [8,1,0,7,3,0,5,0,4,2] [] [] t141430 = true := by
  dsimp only [t141430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175933_ok,t175934_ok,t175935_ok,t175936_ok]
  decide +kernel
def t141429 : CertTree := (.conflictDup 5 7 7 9)
theorem t141429_ok : checkTreeNode 11 72 11 [0,1,7,0,3,9,5,10,4,2] [] [] t141429 = true := by
  decide +kernel
def t141428 : CertTree := (.conflictDup 2 4 4 7)
theorem t141428_ok : checkTreeNode 11 72 11 [0,1,7,10,3,9,5,0,4,2] [] [] t141428 = true := by
  decide +kernel
def t141427 : CertTree := (.advance 0 2 t175932)
theorem t141427_ok : checkTreeNode 11 72 11 [10,1,7,0,3,9,5,0,4,2] [] [] t141427 = true := by
  dsimp only [t141427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175932_ok]
  decide +kernel
def t141426 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t141426_ok : checkTreeNode 11 72 11 [0,1,7,0,3,9,5,0,4,2] [10] [] t141426 = true := by
  decide +kernel
def t141425 : CertTree := (.branch false t175928 [(3,t175929),(5,t175930),(7,t175931)])
theorem t141425_ok : checkTreeNode 11 72 11 [9,1,7,0,3,0,5,0,4,2] [] [] t141425 = true := by
  dsimp only [t141425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175928_ok,t175929_ok,t175930_ok,t175931_ok]
  decide +kernel
def t141424 : CertTree := (.conflictDup 5 7 7 10)
theorem t141424_ok : checkTreeNode 11 72 11 [7,1,0,0,3,10,5,9,4,2] [] [] t141424 = true := by
  decide +kernel
def t141423 : CertTree := (.conflictDup 3 5 7 9)
theorem t141423_ok : checkTreeNode 11 72 11 [7,1,0,10,3,0,5,9,4,2] [] [] t141423 = true := by
  decide +kernel
def t141422 : CertTree := (.conflictDup 0 3 6 9)
theorem t141422_ok : checkTreeNode 11 72 11 [7,1,10,0,3,0,5,9,4,2] [] [] t141422 = true := by
  decide +kernel
def t141421 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141421_ok : checkTreeNode 11 72 11 [7,1,0,0,3,0,5,9,4,2] [10] [] t141421 = true := by
  decide +kernel
def t141420 : CertTree := (.conflictDup 5 7 7 9)
theorem t141420_ok : checkTreeNode 11 72 11 [7,1,0,0,3,9,5,10,4,2] [] [] t141420 = true := by
  decide +kernel
def t141419 : CertTree := (.branch false t175925 [(2,t175926),(7,t175927)])
theorem t141419_ok : checkTreeNode 11 72 11 [7,1,0,10,3,9,5,0,4,2] [] [] t141419 = true := by
  dsimp only [t141419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175925_ok,t175926_ok,t175927_ok]
  decide +kernel
def t141418 : CertTree := (.advance 1 3 t175924)
theorem t141418_ok : checkTreeNode 11 72 11 [7,1,10,0,3,9,5,0,4,2] [] [] t141418 = true := by
  dsimp only [t141418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175924_ok]
  decide +kernel
def t141417 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141417_ok : checkTreeNode 11 72 11 [7,1,0,0,3,9,5,0,4,2] [10] [] t141417 = true := by
  decide +kernel
def t141416 : CertTree := (.branch false t175921 [(2,t175922),(5,t175923)])
theorem t141416_ok : checkTreeNode 11 72 11 [7,1,0,9,3,0,5,10,4,2] [] [] t141416 = true := by
  dsimp only [t141416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175921_ok,t175922_ok,t175923_ok]
  decide +kernel
def t141415 : CertTree := (.branch false t175918 [(2,t175919),(7,t175920)])
theorem t141415_ok : checkTreeNode 11 72 11 [7,1,0,9,3,10,5,0,4,2] [] [] t141415 = true := by
  dsimp only [t141415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175918_ok,t175919_ok,t175920_ok]
  decide +kernel
def t141414 : CertTree := (.advance 1 3 t175917)
theorem t141414_ok : checkTreeNode 11 72 11 [7,1,10,9,3,0,5,0,4,2] [] [] t141414 = true := by
  dsimp only [t141414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175917_ok]
  decide +kernel
def t141413 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141413_ok : checkTreeNode 11 72 11 [7,1,0,9,3,0,5,0,4,2] [10] [] t141413 = true := by
  decide +kernel
def t141412 : CertTree := (.branch false t175913 [(3,t175914),(5,t175915),(7,t175916)])
theorem t141412_ok : checkTreeNode 11 72 11 [7,1,9,0,3,0,5,0,4,2] [] [] t141412 = true := by
  dsimp only [t141412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175913_ok,t175914_ok,t175915_ok,t175916_ok]
  decide +kernel
def t141411 : CertTree := (.branch false t175909 [(2,t175910),(5,t175911),(7,t175912)])
theorem t141411_ok : checkTreeNode 11 72 11 [9,1,0,5,3,0,7,0,4,2] [] [] t141411 = true := by
  dsimp only [t141411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175909_ok,t175910_ok,t175911_ok,t175912_ok]
  decide +kernel
def t102142 : CertTree := (.advance 4 6 t141568)
theorem t102142_ok : checkTreeNode 11 72 10 [8,1,4,0,7,3,0,6,0,2] [] [] t102142 = true := by
  dsimp only [t102142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141568_ok]
  decide +kernel
def t102141 : CertTree := (.dual 4 [(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108)] [])
theorem t102141_ok : checkTreeNode 11 72 10 [7,1,4,0,0,3,0,6,9,2] [] [] t102141 = true := by
  decide +kernel
def t102140 : CertTree := (.conflictDup 0 3 5 7)
theorem t102140_ok : checkTreeNode 11 72 10 [7,1,4,0,0,3,9,6,0,2] [] [] t102140 = true := by
  decide +kernel
def t102139 : CertTree := (.conflictDup 0 3 4 6)
theorem t102139_ok : checkTreeNode 11 72 10 [7,1,4,0,9,3,0,6,0,2] [] [] t102139 = true := by
  decide +kernel
def t102138 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t102138_ok : checkTreeNode 11 72 10 [7,1,4,9,0,3,0,6,0,2] [] [] t102138 = true := by
  decide +kernel
def t102137 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102137_ok : checkTreeNode 11 72 10 [7,1,4,0,0,3,0,6,0,2] [9] [] t102137 = true := by
  decide +kernel
def t102136 : CertTree := (.conflictDup 0 3 8 10)
theorem t102136_ok : checkTreeNode 11 72 10 [6,1,4,0,0,3,0,8,9,2] [] [] t102136 = true := by
  decide +kernel
def t102135 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t102135_ok : checkTreeNode 11 72 10 [6,1,4,0,0,3,9,8,0,2] [] [] t102135 = true := by
  decide +kernel
def t102134 : CertTree := (.branch false t141564 [(3,t141565),(6,t141566),(8,t141567)])
theorem t102134_ok : checkTreeNode 11 72 10 [6,1,4,0,9,3,0,8,0,2] [] [] t102134 = true := by
  dsimp only [t102134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141564_ok,t141565_ok,t141566_ok,t141567_ok]
  decide +kernel
def t102133 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t102133_ok : checkTreeNode 11 72 10 [6,1,4,9,0,3,0,8,0,2] [] [] t102133 = true := by
  decide +kernel
def t102132 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102132_ok : checkTreeNode 11 72 10 [6,1,4,0,0,3,0,8,0,2] [9] [] t102132 = true := by
  decide +kernel
def t102023 : CertTree := (.advance 4 6 t141431)
theorem t102023_ok : checkTreeNode 11 72 10 [8,1,0,0,3,7,5,0,4,2] [] [] t102023 = true := by
  dsimp only [t102023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141431_ok]
  decide +kernel
def t102022 : CertTree := (.advance 3 5 t141430)
theorem t102022_ok : checkTreeNode 11 72 10 [8,1,0,7,3,0,5,0,4,2] [] [] t102022 = true := by
  dsimp only [t102022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141430_ok]
  decide +kernel
def t102021 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t102021_ok : checkTreeNode 11 72 10 [0,1,7,0,3,0,5,9,4,2] [] [] t102021 = true := by
  decide +kernel
def t102020 : CertTree := (.branch false t141426 [(0,t141427),(3,t141428),(7,t141429)])
theorem t102020_ok : checkTreeNode 11 72 10 [0,1,7,0,3,9,5,0,4,2] [] [] t102020 = true := by
  dsimp only [t102020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141426_ok,t141427_ok,t141428_ok,t141429_ok]
  decide +kernel
def t102019 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t102019_ok : checkTreeNode 11 72 10 [0,1,7,9,3,0,5,0,4,2] [] [] t102019 = true := by
  decide +kernel
def t102018 : CertTree := (.advance 0 2 t141425)
theorem t102018_ok : checkTreeNode 11 72 10 [9,1,7,0,3,0,5,0,4,2] [] [] t102018 = true := by
  dsimp only [t102018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141425_ok]
  decide +kernel
def t102017 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t102017_ok : checkTreeNode 11 72 10 [0,1,7,0,3,0,5,0,4,2] [9] [] t102017 = true := by
  decide +kernel
def t102016 : CertTree := (.branch false t141421 [(2,t141422),(3,t141423),(5,t141424)])
theorem t102016_ok : checkTreeNode 11 72 10 [7,1,0,0,3,0,5,9,4,2] [] [] t102016 = true := by
  dsimp only [t102016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141421_ok,t141422_ok,t141423_ok,t141424_ok]
  decide +kernel
def t102015 : CertTree := (.branch false t141417 [(2,t141418),(3,t141419),(7,t141420)])
theorem t102015_ok : checkTreeNode 11 72 10 [7,1,0,0,3,9,5,0,4,2] [] [] t102015 = true := by
  dsimp only [t102015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141417_ok,t141418_ok,t141419_ok,t141420_ok]
  decide +kernel
def t102014 : CertTree := (.branch false t141413 [(2,t141414),(5,t141415),(7,t141416)])
theorem t102014_ok : checkTreeNode 11 72 10 [7,1,0,9,3,0,5,0,4,2] [] [] t102014 = true := by
  dsimp only [t102014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141413_ok,t141414_ok,t141415_ok,t141416_ok]
  decide +kernel
def t102013 : CertTree := (.advance 1 3 t141412)
theorem t102013_ok : checkTreeNode 11 72 10 [7,1,9,0,3,0,5,0,4,2] [] [] t102013 = true := by
  dsimp only [t102013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141412_ok]
  decide +kernel
def t102012 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102012_ok : checkTreeNode 11 72 10 [7,1,0,0,3,0,5,0,4,2] [9] [] t102012 = true := by
  decide +kernel
def t102011 : CertTree := (.dual 10003 [(714,p 0x990628731058a3107),(715,p 0x78e628631058a3107)] [])
theorem t102011_ok : checkTreeNode 11 72 10 [0,1,0,5,3,0,7,9,4,2] [] [] t102011 = true := by
  decide +kernel
def t102010 : CertTree := (.dual 10 [(1,p 0x15290714830841468a310b)] [])
theorem t102010_ok : checkTreeNode 11 72 10 [0,1,0,5,3,9,7,0,4,2] [] [] t102010 = true := by
  decide +kernel
def t102009 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t102009_ok : checkTreeNode 11 72 10 [0,1,9,5,3,0,7,0,4,2] [] [] t102009 = true := by
  decide +kernel
def t102008 : CertTree := (.advance 0 2 t141411)
theorem t102008_ok : checkTreeNode 11 72 10 [9,1,0,5,3,0,7,0,4,2] [] [] t102008 = true := by
  dsimp only [t102008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141411_ok]
  decide +kernel
def t102007 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t102007_ok : checkTreeNode 11 72 10 [0,1,0,5,3,0,7,0,4,2] [9] [] t102007 = true := by
  decide +kernel
def t63090 : CertTree := (.conflictDup 4 6 8 10)
theorem t63090_ok : checkTreeNode 11 72 9 [0,1,4,0,7,3,0,6,8,2] [] [] t63090 = true := by
  decide +kernel
def t63089 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f18830a410b),(2,p 0x15292814938d1483084109),(2,p 0x1529280a4207),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t63089_ok : checkTreeNode 11 72 9 [0,1,4,0,7,3,8,6,0,2] [] [] t63089 = true := by
  decide +kernel
def t63088 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t63088_ok : checkTreeNode 11 72 9 [0,1,4,8,7,3,0,6,0,2] [] [] t63088 = true := by
  decide +kernel
def t63087 : CertTree := (.advance 0 2 t102142)
theorem t63087_ok : checkTreeNode 11 72 9 [8,1,4,0,7,3,0,6,0,2] [] [] t63087 = true := by
  dsimp only [t63087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102142_ok]
  decide +kernel
def t63086 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63086_ok : checkTreeNode 11 72 9 [0,1,4,0,7,3,0,6,0,2] [8] [] t63086 = true := by
  decide +kernel
def t63085 : CertTree := (.branch false t102137 [(3,t102138),(4,t102139),(6,t102140),(8,t102141)])
theorem t63085_ok : checkTreeNode 11 72 9 [7,1,4,0,0,3,0,6,0,2] [] [] t63085 = true := by
  dsimp only [t63085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102137_ok,t102138_ok,t102139_ok,t102140_ok,t102141_ok]
  decide +kernel
def t63084 : CertTree := (.dual 8 [(1,p 0x2a88e730d24420c2104),(1,p 0x2278e730d24420c2104),(1,p 0x44f1ce61a2108),(1,p 0x111ce71a2108)] [])
theorem t63084_ok : checkTreeNode 11 72 9 [6,1,4,0,0,3,0,0,8,2] [] [] t63084 = true := by
  decide +kernel
def t63083 : CertTree := (.branch false t102132 [(3,t102133),(4,t102134),(6,t102135),(8,t102136)])
theorem t63083_ok : checkTreeNode 11 72 9 [6,1,4,0,0,3,0,8,0,2] [] [] t63083 = true := by
  dsimp only [t63083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102132_ok,t102133_ok,t102134_ok,t102135_ok,t102136_ok]
  decide +kernel
def t63082 : CertTree := (.conflictDup 0 3 5 7)
theorem t63082_ok : checkTreeNode 11 72 9 [6,1,4,0,0,3,8,0,0,2] [] [] t63082 = true := by
  decide +kernel
def t63081 : CertTree := (.conflictDup 0 3 4 6)
theorem t63081_ok : checkTreeNode 11 72 9 [6,1,4,0,8,3,0,0,0,2] [] [] t63081 = true := by
  decide +kernel
def t63080 : CertTree := (.dual 10000 [(1053,p 0x155511ce61a2948),(526,p 0x154d11ce61a2948),(1053,p 0x154511ce61a2948),(526,p 0x1544f1ce61a2948),(526,p 0x5513c7398294a)] [])
theorem t63080_ok : checkTreeNode 11 72 9 [6,1,4,8,0,3,0,0,0,2] [] [] t63080 = true := by
  decide +kernel
def t63079 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t63079_ok : checkTreeNode 11 72 9 [6,1,4,0,0,3,0,0,0,2] [8] [] t63079 = true := by
  decide +kernel
def t62996 : CertTree := (.conflictDup 5 7 7 9)
theorem t62996_ok : checkTreeNode 11 72 9 [0,1,0,0,3,7,5,8,4,2] [] [] t62996 = true := by
  decide +kernel
def t62995 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62995_ok : checkTreeNode 11 72 9 [0,1,0,8,3,7,5,0,4,2] [] [] t62995 = true := by
  decide +kernel
def t62994 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t62994_ok : checkTreeNode 11 72 9 [0,1,8,0,3,7,5,0,4,2] [] [] t62994 = true := by
  decide +kernel
def t62993 : CertTree := (.advance 0 2 t102023)
theorem t62993_ok : checkTreeNode 11 72 9 [8,1,0,0,3,7,5,0,4,2] [] [] t62993 = true := by
  dsimp only [t62993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102023_ok]
  decide +kernel
def t62992 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t62992_ok : checkTreeNode 11 72 9 [0,1,0,0,3,7,5,0,4,2] [8] [] t62992 = true := by
  decide +kernel
def t62991 : CertTree := (.dual 9 [(1,p 0x88e628631058a3107),(1,p 0x3c63143863105),(2,p 0x5)] [])
theorem t62991_ok : checkTreeNode 11 72 9 [0,1,0,7,3,0,5,8,4,2] [] [] t62991 = true := by
  decide +kernel
def t62990 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62990_ok : checkTreeNode 11 72 9 [0,1,0,7,3,8,5,0,4,2] [] [] t62990 = true := by
  decide +kernel
def t62989 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62989_ok : checkTreeNode 11 72 9 [0,1,8,7,3,0,5,0,4,2] [] [] t62989 = true := by
  decide +kernel
def t62988 : CertTree := (.advance 0 2 t102022)
theorem t62988_ok : checkTreeNode 11 72 9 [8,1,0,7,3,0,5,0,4,2] [] [] t62988 = true := by
  dsimp only [t62988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102022_ok]
  decide +kernel
def t62987 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62987_ok : checkTreeNode 11 72 9 [0,1,0,7,3,0,5,0,4,2] [8] [] t62987 = true := by
  decide +kernel
def t62986 : CertTree := (.branch false t102017 [(0,t102018),(3,t102019),(5,t102020),(7,t102021)])
theorem t62986_ok : checkTreeNode 11 72 9 [0,1,7,0,3,0,5,0,4,2] [] [] t62986 = true := by
  dsimp only [t62986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102017_ok,t102018_ok,t102019_ok,t102020_ok,t102021_ok]
  decide +kernel
def t62985 : CertTree := (.branch false t102012 [(2,t102013),(3,t102014),(5,t102015),(7,t102016)])
theorem t62985_ok : checkTreeNode 11 72 9 [7,1,0,0,3,0,5,0,4,2] [] [] t62985 = true := by
  dsimp only [t62985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102012_ok,t102013_ok,t102014_ok,t102015_ok,t102016_ok]
  decide +kernel
def t62984 : CertTree := (.branch false t102007 [(0,t102008),(2,t102009),(5,t102010),(7,t102011)])
theorem t62984_ok : checkTreeNode 11 72 9 [0,1,0,5,3,0,7,0,4,2] [] [] t62984 = true := by
  dsimp only [t62984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102007_ok,t102008_ok,t102009_ok,t102010_ok,t102011_ok]
  decide +kernel
def t32199 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t32199_ok : checkTreeNode 11 72 8 [0,1,4,0,0,3,0,6,7,2] [] [] t32199 = true := by
  decide +kernel
def t32198 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t32198_ok : checkTreeNode 11 72 8 [0,1,4,0,0,3,7,6,0,2] [] [] t32198 = true := by
  decide +kernel
def t32197 : CertTree := (.branch false t63086 [(0,t63087),(3,t63088),(6,t63089),(8,t63090)])
theorem t32197_ok : checkTreeNode 11 72 8 [0,1,4,0,7,3,0,6,0,2] [] [] t32197 = true := by
  dsimp only [t32197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63086_ok,t63087_ok,t63088_ok,t63089_ok,t63090_ok]
  decide +kernel
def t32196 : CertTree := (.dual 9999 [(833,p 0xa94941524e61e314818a30a5109),(417,p 0x54a4a0990730d18a40c5189),(208,p 0x54a4a088e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t32196_ok : checkTreeNode 11 72 8 [0,1,4,7,0,3,0,6,0,2] [] [] t32196 = true := by
  decide +kernel
def t32195 : CertTree := (.advance 0 2 t63085)
theorem t32195_ok : checkTreeNode 11 72 8 [7,1,4,0,0,3,0,6,0,2] [] [] t32195 = true := by
  dsimp only [t32195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63085_ok]
  decide +kernel
def t32194 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t32194_ok : checkTreeNode 11 72 8 [0,1,4,0,0,3,0,6,0,2] [7] [] t32194 = true := by
  decide +kernel
def t32193 : CertTree := (.branch false t63079 [(3,t63080),(4,t63081),(6,t63082),(7,t63083),(8,t63084)])
theorem t32193_ok : checkTreeNode 11 72 8 [6,1,4,0,0,3,0,0,0,2] [] [] t32193 = true := by
  dsimp only [t32193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63079_ok,t63080_ok,t63081_ok,t63082_ok,t63083_ok,t63084_ok]
  decide +kernel
def t32161 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t32161_ok : checkTreeNode 11 72 8 [0,1,0,0,3,0,5,7,4,2] [] [] t32161 = true := by
  decide +kernel
def t32160 : CertTree := (.branch false t62992 [(0,t62993),(2,t62994),(3,t62995),(7,t62996)])
theorem t32160_ok : checkTreeNode 11 72 8 [0,1,0,0,3,7,5,0,4,2] [] [] t32160 = true := by
  dsimp only [t32160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62992_ok,t62993_ok,t62994_ok,t62995_ok,t62996_ok]
  decide +kernel
def t32159 : CertTree := (.branch false t62987 [(0,t62988),(2,t62989),(5,t62990),(7,t62991)])
theorem t32159_ok : checkTreeNode 11 72 8 [0,1,0,7,3,0,5,0,4,2] [] [] t32159 = true := by
  dsimp only [t32159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62987_ok,t62988_ok,t62989_ok,t62990_ok,t62991_ok]
  decide +kernel
def t32158 : CertTree := (.advance 1 3 t62986)
theorem t32158_ok : checkTreeNode 11 72 8 [0,1,7,0,3,0,5,0,4,2] [] [] t32158 = true := by
  dsimp only [t32158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62986_ok]
  decide +kernel
def t32157 : CertTree := (.advance 0 2 t62985)
theorem t32157_ok : checkTreeNode 11 72 8 [7,1,0,0,3,0,5,0,4,2] [] [] t32157 = true := by
  dsimp only [t32157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62985_ok]
  decide +kernel
def t32156 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t32156_ok : checkTreeNode 11 72 8 [0,1,0,0,3,0,5,0,4,2] [7] [] t32156 = true := by
  decide +kernel
def t32155 : CertTree := (.dual 2 [(1,p 0xf1ce6163863105)] [])
theorem t32155_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,0,7,4,2] [] [] t32155 = true := by
  decide +kernel
def t32154 : CertTree := (.dual 2 [(1,p 0x2508163863105)] [])
theorem t32154_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,7,0,4,2] [] [] t32154 = true := by
  decide +kernel
def t32153 : CertTree := (.dual 2 [(1,p 0x133c73983863105)] [])
theorem t32153_ok : checkTreeNode 11 72 8 [0,1,0,7,3,5,0,0,4,2] [] [] t32153 = true := by
  decide +kernel
def t32152 : CertTree := (.conflictDup 1 3 4 6)
theorem t32152_ok : checkTreeNode 11 72 8 [0,1,7,0,3,5,0,0,4,2] [] [] t32152 = true := by
  decide +kernel
def t32151 : CertTree := (.conflictDup 0 2 4 6)
theorem t32151_ok : checkTreeNode 11 72 8 [7,1,0,0,3,5,0,0,4,2] [] [] t32151 = true := by
  decide +kernel
def t32150 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t32150_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,0,0,4,2] [7] [] t32150 = true := by
  decide +kernel
def t32149 : CertTree := (.dual 9 [(1,p 0x2a78e628631058a3107),(1,p 0xf3463143863105),(2,p 0x78c6305)] [])
theorem t32149_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,0,7,4,2] [] [] t32149 = true := by
  decide +kernel
def t32148 : CertTree := (.advance 3 5 t62984)
theorem t32148_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,7,0,4,2] [] [] t32148 = true := by
  dsimp only [t32148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62984_ok]
  decide +kernel
def t32147 : CertTree := (.dual 9999 [(769,p 0x55520e60e728739068c310b),(769,p 0x153c73983863105),(2308,p 0x88e7385)] [])
theorem t32147_ok : checkTreeNode 11 72 8 [0,1,0,5,3,7,0,0,4,2] [] [] t32147 = true := by
  decide +kernel
def t32146 : CertTree := (.conflictDup 1 3 3 5)
theorem t32146_ok : checkTreeNode 11 72 8 [0,1,7,5,3,0,0,0,4,2] [] [] t32146 = true := by
  decide +kernel
def t32145 : CertTree := (.conflictDup 0 2 3 5)
theorem t32145_ok : checkTreeNode 11 72 8 [7,1,0,5,3,0,0,0,4,2] [] [] t32145 = true := by
  decide +kernel
def t32144 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32144_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,0,0,4,2] [7] [] t32144 = true := by
  decide +kernel
def t13564 : CertTree := (.dual 25 [(1,p 0xaaa51cc44f18830c4109),(4,p 0xa9e39cc3491083084107),(2,p 0x113c73986884207),(1,p 0x44f1ce60c5287)] [])
theorem t13564_ok : checkTreeNode 11 72 7 [0,1,4,0,0,3,0,0,6,2] [] [] t13564 = true := by
  decide +kernel
def t13563 : CertTree := (.branch false t32194 [(0,t32195),(3,t32196),(4,t32197),(6,t32198),(8,t32199)])
theorem t13563_ok : checkTreeNode 11 72 7 [0,1,4,0,0,3,0,6,0,2] [] [] t13563 = true := by
  dsimp only [t13563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32194_ok,t32195_ok,t32196_ok,t32197_ok,t32198_ok,t32199_ok]
  decide +kernel
def t13562 : CertTree := (.dual 9999 [(204,p 0x1554a41c520c44f18830c4109),(612,p 0x1554841c420c3c91083084107),(408,p 0x154c841c420c3c91083084107),(613,p 0xaa6420e3c91083084107),(714,p 0x2a42103491083084107),(714,p 0x5484206884207)] [])
theorem t13562_ok : checkTreeNode 11 72 7 [0,1,4,0,0,3,6,0,0,2] [] [] t13562 = true := by
  decide +kernel
def t13561 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t13561_ok : checkTreeNode 11 72 7 [0,1,4,0,6,3,0,0,0,2] [] [] t13561 = true := by
  decide +kernel
def t13560 : CertTree := (.dual 16 [(1,p 0x1555324e61e314818a30c5109),(1,p 0x1555120e60e5287),(1,p 0x1554f1ce60c5287),(1,p 0x1544f1ce60c5287),(3,p 0x3)] [])
theorem t13560_ok : checkTreeNode 11 72 7 [0,1,4,6,0,3,0,0,0,2] [] [] t13560 = true := by
  decide +kernel
def t13559 : CertTree := (.advance 0 2 t32193)
theorem t13559_ok : checkTreeNode 11 72 7 [6,1,4,0,0,3,0,0,0,2] [] [] t13559 = true := by
  dsimp only [t13559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32193_ok]
  decide +kernel
def t13558 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t13558_ok : checkTreeNode 11 72 7 [0,1,4,0,0,3,0,0,0,2] [6] [] t13558 = true := by
  decide +kernel
def t13550 : CertTree := (.branch false t32156 [(0,t32157),(2,t32158),(3,t32159),(5,t32160),(7,t32161)])
theorem t13550_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,5,0,4,2] [] [] t13550 = true := by
  dsimp only [t13550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32156_ok,t32157_ok,t32158_ok,t32159_ok,t32160_ok,t32161_ok]
  decide +kernel
def t13549 : CertTree := (.branch false t32150 [(0,t32151),(2,t32152),(3,t32153),(6,t32154),(7,t32155)])
theorem t13549_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,0,4,2] [] [] t13549 = true := by
  dsimp only [t13549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32150_ok,t32151_ok,t32152_ok,t32153_ok,t32154_ok,t32155_ok]
  decide +kernel
def t13548 : CertTree := (.branch false t32144 [(0,t32145),(2,t32146),(5,t32147),(6,t32148),(7,t32149)])
theorem t13548_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,0,4,2] [] [] t13548 = true := by
  dsimp only [t13548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32144_ok,t32145_ok,t32146_ok,t32147_ok,t32148_ok,t32149_ok]
  decide +kernel
def t4406 : CertTree := (.branch false t13558 [(0,t13559),(3,t13560),(4,t13561),(6,t13562),(7,t13563),(8,t13564)])
theorem t4406_ok : checkTreeNode 11 72 6 [0,1,4,0,0,3,0,0,0,2] [] [] t4406 = true := by
  dsimp only [t4406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13558_ok,t13559_ok,t13560_ok,t13561_ok,t13562_ok,t13563_ok,t13564_ok]
  decide +kernel
def t4404 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4404_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,5,4,2] [] [] t4404 = true := by
  decide +kernel
def t4403 : CertTree := (.advance 8 10 t13550)
theorem t4403_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,5,0,4,2] [] [] t4403 = true := by
  dsimp only [t4403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13550_ok]
  decide +kernel
def t4402 : CertTree := (.advance 8 10 t13549)
theorem t4402_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,0,0,4,2] [] [] t4402 = true := by
  dsimp only [t4402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13549_ok]
  decide +kernel
def t4401 : CertTree := (.advance 8 10 t13548)
theorem t4401_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,0,0,4,2] [] [] t4401 = true := by
  dsimp only [t4401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13548_ok]
  decide +kernel
def t4400 : CertTree := (.conflictDup 1 3 8 10)
theorem t4400_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,0,0,4,2] [] [] t4400 = true := by
  decide +kernel
def t4399 : CertTree := (.conflictDup 0 2 8 10)
theorem t4399_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,0,0,4,2] [] [] t4399 = true := by
  decide +kernel
def t4398 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t4398_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,0,4,2] [5] [] t4398 = true := by
  decide +kernel
def t1106 : CertTree := (.advance 1 3 t4406)
theorem t1106_ok : checkTreeNode 11 72 5 [0,1,4,0,0,3,0,0,0,2] [] [] t1106 = true := by
  dsimp only [t1106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4406_ok]
  decide +kernel
def t1104 : CertTree := (.dual 30 [(1,p 0x55554a39889e68a310b),(2,p 0x55554839879a5883109),(2,p 0x5553c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t1104_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,0,0,2] [4] [] t1104 = true := by
  decide +kernel
def t1103 : CertTree := (.branch false t4398 [(0,t4399),(2,t4400),(3,t4401),(5,t4402),(6,t4403),(7,t4404)])
theorem t1103_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,0,4,2] [] [] t1103 = true := by
  dsimp only [t1103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4398_ok,t4399_ok,t4400_ok,t4401_ok,t4402_ok,t4403_ok,t4404_ok]
  decide +kernel
end Pure11L72
