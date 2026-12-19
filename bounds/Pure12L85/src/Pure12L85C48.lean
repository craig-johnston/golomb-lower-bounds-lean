import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159899 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t159899_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,11,12,6,4,5] [] [] t159899 = true := by
  decide +kernel
def t159898 : CertTree := (.conflictDup 4 6 8 11)
theorem t159898_ok : checkTreeNode 12 85 13 [1,7,0,2,12,3,11,0,6,4,5] [] [] t159898 = true := by
  decide +kernel
def t159897 : CertTree := (.conflictDup 2 4 5 7)
theorem t159897_ok : checkTreeNode 12 85 13 [1,7,12,2,0,3,11,0,6,4,5] [] [] t159897 = true := by
  decide +kernel
def t159896 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159896_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,11,0,6,4,5] [12] [] t159896 = true := by
  decide +kernel
def t159895 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t159895_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,12,10,4,5] [] [] t159895 = true := by
  decide +kernel
def t159894 : CertTree := (.conflictDup 3 5 8 10)
theorem t159894_ok : checkTreeNode 12 85 13 [1,6,0,2,12,3,8,0,10,4,5] [] [] t159894 = true := by
  decide +kernel
def t159893 : CertTree := (.conflictDup 0 3 8 11)
theorem t159893_ok : checkTreeNode 12 85 13 [1,6,12,2,0,3,8,0,10,4,5] [] [] t159893 = true := by
  decide +kernel
def t159892 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159892_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,0,10,4,5] [12] [] t159892 = true := by
  decide +kernel
def t121232 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t121232_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,0,11,6,4,5] [] [] t121232 = true := by
  decide +kernel
def t121231 : CertTree := (.branch false t159896 [(2,t159897),(4,t159898),(7,t159899)])
theorem t121231_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,11,0,6,4,5] [] [] t121231 = true := by
  dsimp only [t121231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159896_ok,t159897_ok,t159898_ok,t159899_ok]
  decide +kernel
def t121230 : CertTree := (.dual 2 [(1,p 0x113c739820c6)] [])
theorem t121230_ok : checkTreeNode 12 85 12 [1,7,0,2,11,3,0,0,6,4,5] [] [] t121230 = true := by
  decide +kernel
def t121229 : CertTree := (.dual 5 [(1,p 0x55120e61e3148)] [])
theorem t121229_ok : checkTreeNode 12 85 12 [1,7,11,2,0,3,0,0,6,4,5] [] [] t121229 = true := by
  decide +kernel
def t121228 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t121228_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,0,0,6,4,5] [11] [] t121228 = true := by
  decide +kernel
def t121227 : CertTree := (.dual 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(333,p 0x1a3148)] [])
theorem t121227_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,11,10,8,4,5] [] [] t121227 = true := by
  decide +kernel
def t121226 : CertTree := (.dual 2 [(1,p 0x3c739820c6)] [])
theorem t121226_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,0,10,8,4,5] [] [] t121226 = true := by
  decide +kernel
def t121225 : CertTree := (.conflictDup 1 3 8 11)
theorem t121225_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,0,10,8,4,5] [] [] t121225 = true := by
  decide +kernel
def t121224 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121224_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,0,10,8,4,5] [11] [] t121224 = true := by
  decide +kernel
def t121223 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t121223_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,10,11,8,4,5] [] [] t121223 = true := by
  decide +kernel
def t121222 : CertTree := (.conflictDup 3 5 5 7)
theorem t121222_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,10,0,8,4,5] [] [] t121222 = true := by
  decide +kernel
def t121221 : CertTree := (.conflictDup 1 3 8 11)
theorem t121221_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,10,0,8,4,5] [] [] t121221 = true := by
  decide +kernel
def t121220 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121220_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,10,0,8,4,5] [11] [] t121220 = true := by
  decide +kernel
def t121219 : CertTree := (.conflictDup 6 8 8 11)
theorem t121219_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,11,8,10,4,5] [] [] t121219 = true := by
  decide +kernel
def t121218 : CertTree := (.conflictDup 4 6 8 10)
theorem t121218_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,0,8,10,4,5] [] [] t121218 = true := by
  decide +kernel
def t121217 : CertTree := (.conflictDup 1 4 8 11)
theorem t121217_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,0,8,10,4,5] [] [] t121217 = true := by
  decide +kernel
def t121216 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121216_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,0,8,10,4,5] [11] [] t121216 = true := by
  decide +kernel
def t121215 : CertTree := (.branch false t159892 [(2,t159893),(4,t159894),(7,t159895)])
theorem t121215_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,8,0,10,4,5] [] [] t121215 = true := by
  dsimp only [t121215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159892_ok,t159893_ok,t159894_ok,t159895_ok]
  decide +kernel
def t84214 : CertTree := (.branch false t121228 [(2,t121229),(4,t121230),(6,t121231),(7,t121232)])
theorem t84214_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,0,0,6,4,5] [] [] t84214 = true := by
  dsimp only [t84214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121228_ok,t121229_ok,t121230_ok,t121231_ok,t121232_ok]
  decide +kernel
def t84213 : CertTree := (.branch false t121224 [(2,t121225),(4,t121226),(6,t121227)])
theorem t84213_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,10,8,4,5] [] [] t84213 = true := by
  dsimp only [t84213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121224_ok,t121225_ok,t121226_ok,t121227_ok]
  decide +kernel
def t84212 : CertTree := (.branch false t121220 [(2,t121221),(4,t121222),(7,t121223)])
theorem t84212_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,10,0,8,4,5] [] [] t84212 = true := by
  dsimp only [t84212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121220_ok,t121221_ok,t121222_ok,t121223_ok]
  decide +kernel
def t84211 : CertTree := (.conflictDup 3 5 8 10)
theorem t84211_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,0,0,8,4,5] [] [] t84211 = true := by
  decide +kernel
def t84210 : CertTree := (.conflictDup 0 3 8 11)
theorem t84210_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,0,0,8,4,5] [] [] t84210 = true := by
  decide +kernel
def t84209 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84209_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,0,8,4,5] [10] [] t84209 = true := by
  decide +kernel
def t84208 : CertTree := (.branch false t121216 [(2,t121217),(4,t121218),(6,t121219)])
theorem t84208_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,8,10,4,5] [] [] t84208 = true := by
  dsimp only [t84208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121216_ok,t121217_ok,t121218_ok,t121219_ok]
  decide +kernel
def t84207 : CertTree := (.dual 10002 [(417,p 0x5cb4a05a4e2d2622414834618830c2),(416,p 0x2e5a5025271e394824418820c2),(417,p 0x1729281a314824418820c2)] [])
theorem t84207_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,10,8,0,4,5] [] [] t84207 = true := by
  decide +kernel
def t84206 : CertTree := (.dual 9998 [(476,p 0x5cb4a0b94730839441c834618830c2),(476,p 0x5cb4a0890730739439c834518820c2),(953,p 0xa4a439ce)] [])
theorem t84206_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,0,8,0,4,5] [] [] t84206 = true := by
  decide +kernel
def t84205 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84205_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,0,8,0,4,5] [] [] t84205 = true := by
  decide +kernel
def t84204 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84204_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,8,0,4,5] [10] [] t84204 = true := by
  decide +kernel
def t84203 : CertTree := (.advance 5 7 t121215)
theorem t84203_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,0,10,4,5] [] [] t84203 = true := by
  dsimp only [t84203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121215_ok]
  decide +kernel
def t84202 : CertTree := (.dual 10002 [(233,p 0x5cb4a05a4e2d262241483c618830c2),(697,p 0x2e5a5025271e394824418820c2),(465,p 0x1729281e314824418820c2)] [])
theorem t84202_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,10,0,4,5] [] [] t84202 = true := by
  decide +kernel
def t84201 : CertTree := (.dual 9999 [(714,p 0x2eb928389418420a34618830c2),(715,p 0x1521080e18c4),(2857,p 0x264210)] [])
theorem t84201_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,8,0,0,4,5] [] [] t84201 = true := by
  decide +kernel
def t84200 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t84200_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,8,0,0,4,5] [] [] t84200 = true := by
  decide +kernel
def t84199 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84199_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,0,0,4,5] [10] [] t84199 = true := by
  decide +kernel
def t48319 : CertTree := (.advance 8 10 t84214)
theorem t48319_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,0,0,6,4,5] [] [] t48319 = true := by
  dsimp only [t48319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84214_ok]
  decide +kernel
def t48318 : CertTree := (.branch false t84209 [(2,t84210),(4,t84211),(6,t84212),(7,t84213)])
theorem t48318_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,0,0,8,4,5] [] [] t48318 = true := by
  dsimp only [t48318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84209_ok,t84210_ok,t84211_ok,t84212_ok,t84213_ok]
  decide +kernel
def t48317 : CertTree := (.branch false t84204 [(2,t84205),(4,t84206),(6,t84207),(8,t84208)])
theorem t48317_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,0,8,0,4,5] [] [] t48317 = true := by
  dsimp only [t48317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84204_ok,t84205_ok,t84206_ok,t84207_ok,t84208_ok]
  decide +kernel
def t48316 : CertTree := (.branch false t84199 [(2,t84200),(4,t84201),(7,t84202),(8,t84203)])
theorem t48316_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,8,0,0,4,5] [] [] t48316 = true := by
  dsimp only [t48316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84199_ok,t84200_ok,t84201_ok,t84202_ok,t84203_ok]
  decide +kernel
def t24757 : CertTree := (.advance 9 11 t48319)
theorem t24757_ok : checkTreeNode 12 85 9 [1,7,0,2,0,3,0,0,6,4,5] [] [] t24757 = true := by
  dsimp only [t24757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48319_ok]
  decide +kernel
def t24756 : CertTree := (.advance 9 11 t48318)
theorem t24756_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,0,8,4,5] [] [] t24756 = true := by
  dsimp only [t24756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48318_ok]
  decide +kernel
def t24755 : CertTree := (.advance 9 11 t48317)
theorem t24755_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,8,0,4,5] [] [] t24755 = true := by
  dsimp only [t24755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48317_ok]
  decide +kernel
def t24754 : CertTree := (.advance 9 11 t48316)
theorem t24754_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,8,0,0,4,5] [] [] t24754 = true := by
  dsimp only [t24754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48316_ok]
  decide +kernel
def t24753 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t24753_ok : checkTreeNode 12 85 9 [1,6,0,2,8,3,0,0,0,4,5] [] [] t24753 = true := by
  decide +kernel
def t24752 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t24752_ok : checkTreeNode 12 85 9 [1,6,8,2,0,3,0,0,0,4,5] [] [] t24752 = true := by
  decide +kernel
def t24751 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24751_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,0,0,4,5] [8] [] t24751 = true := by
  decide +kernel
def t12027 : CertTree := (.dual 10003 [(357,p 0x2e49cc4462905922082),(1072,p 0x2641cc3c62905922082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t12027_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,7,6,4,5] [] [] t12027 = true := by
  decide +kernel
def t12026 : CertTree := (.conflictDup 5 7 8 10)
theorem t12026_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,7,0,6,4,5] [] [] t12026 = true := by
  decide +kernel
def t12025 : CertTree := (.conflictDup 3 5 9 11)
theorem t12025_ok : checkTreeNode 12 85 8 [1,0,0,2,7,3,0,0,6,4,5] [] [] t12025 = true := by
  decide +kernel
def t12024 : CertTree := (.conflictDup 2 4 9 11)
theorem t12024_ok : checkTreeNode 12 85 8 [1,0,7,2,0,3,0,0,6,4,5] [] [] t12024 = true := by
  decide +kernel
def t12023 : CertTree := (.advance 0 2 t24757)
theorem t12023_ok : checkTreeNode 12 85 8 [1,7,0,2,0,3,0,0,6,4,5] [] [] t12023 = true := by
  dsimp only [t12023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24757_ok]
  decide +kernel
def t12022 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12022_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,0,6,4,5] [7] [] t12022 = true := by
  decide +kernel
def t12021 : CertTree := (.branch false t24751 [(2,t24752),(4,t24753),(6,t24754),(7,t24755),(8,t24756)])
theorem t12021_ok : checkTreeNode 12 85 8 [1,6,0,2,0,3,0,0,0,4,5] [] [] t12021 = true := by
  dsimp only [t12021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24751_ok,t24752_ok,t24753_ok,t24754_ok,t24755_ok,t24756_ok]
  decide +kernel
def t4990 : CertTree := (.branch false t12022 [(1,t12023),(2,t12024),(4,t12025),(6,t12026),(7,t12027)])
theorem t4990_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,6,4,5] [] [] t4990 = true := by
  dsimp only [t4990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12022_ok,t12023_ok,t12024_ok,t12025_ok,t12026_ok,t12027_ok]
  decide +kernel
def t4989 : CertTree := (.dual 10004 [(556,p 0x172d282e59cc44829069a3082),(555,p 0x172d282241cc3462904922082),(1111,p 0x1084)] [])
theorem t4989_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,6,0,4,5] [] [] t4989 = true := by
  decide +kernel
def t4988 : CertTree := (.conflictDup 5 7 9 11)
theorem t4988_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,6,0,0,4,5] [] [] t4988 = true := by
  decide +kernel
def t4987 : CertTree := (.conflictDup 4 6 9 11)
theorem t4987_ok : checkTreeNode 12 85 7 [1,0,0,2,6,3,0,0,0,4,5] [] [] t4987 = true := by
  decide +kernel
def t4986 : CertTree := (.dual 10002 [(1111,p 0x175d320e61e314818a3122082),(556,p 0x174d120e61a294814a3122082)] [])
theorem t4986_ok : checkTreeNode 12 85 7 [1,0,6,2,0,3,0,0,0,4,5] [] [] t4986 = true := by
  decide +kernel
def t4985 : CertTree := (.advance 0 2 t12021)
theorem t4985_ok : checkTreeNode 12 85 7 [1,6,0,2,0,3,0,0,0,4,5] [] [] t4985 = true := by
  dsimp only [t4985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12021_ok]
  decide +kernel
def t4984 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t4984_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,0,4,5] [6] [] t4984 = true := by
  decide +kernel
def t1750 : CertTree := (.branch false t4984 [(1,t4985),(2,t4986),(4,t4987),(6,t4988),(7,t4989),(8,t4990)])
theorem t1750_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,0,4,5] [] [] t1750 = true := by
  dsimp only [t1750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4984_ok,t4985_ok,t4986_ok,t4987_ok,t4988_ok,t4989_ok,t4990_ok]
  decide +kernel
def t1749 : CertTree := (.dual 6 [(1,p 0xb96b50b5a4ba241cc3c72904922082)] [])
theorem t1749_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,5,4,0] [] [] t1749 = true := by
  decide +kernel
def t1748 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc3c72904922082)] [])
theorem t1748_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,5,0,4,0] [] [] t1748 = true := by
  decide +kernel
def t1747 : CertTree := (.dual 6 [(1,p 0xb96b5175c841c420c3c72904922082)] [])
theorem t1747_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,5,0,0,4,0] [] [] t1747 = true := by
  decide +kernel
def t1746 : CertTree := (.dual 6 [(1,p 0xb96b5175d120e60e72873904922082)] [])
theorem t1746_ok : checkTreeNode 12 85 6 [1,0,0,2,5,3,0,0,0,4,0] [] [] t1746 = true := by
  decide +kernel
def t1745 : CertTree := (.dual 6 [(1,p 0x5cb5a8bae890730f1ca4122082)] [])
theorem t1745_ok : checkTreeNode 12 85 6 [1,0,5,2,0,3,0,0,0,4,0] [] [] t1745 = true := by
  decide +kernel
def t1744 : CertTree := (.dual 6 [(1,p 0xb96b5175d120e61e394824418820c2)] [])
theorem t1744_ok : checkTreeNode 12 85 6 [1,5,0,2,0,3,0,0,0,4,0] [] [] t1744 = true := by
  decide +kernel
def t1743 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t1743_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,0,4,0] [5] [] t1743 = true := by
  decide +kernel
def t452 : CertTree := (.branch false t1743 [(1,t1744),(2,t1745),(4,t1746),(6,t1747),(7,t1748),(8,t1749),(10,t1750)])
theorem t452_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,0,0,0,4,0] [] [] t452 = true := by
  dsimp only [t452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1743_ok,t1744_ok,t1745_ok,t1746_ok,t1747_ok,t1748_ok,t1749_ok,t1750_ok]
  decide +kernel
end Pure12L85
