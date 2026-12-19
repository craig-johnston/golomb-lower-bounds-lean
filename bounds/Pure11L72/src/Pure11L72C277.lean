import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230243 : CertTree := (.conflictDup 2 5 7 10)
theorem t230243_ok : checkTreeNode 11 72 18 [6,9,1,13,8,4,7,17,3,2] [] [] t230243 = true := by
  decide +kernel
def t230242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230242_ok : checkTreeNode 11 72 18 [6,9,1,13,8,4,7,0,3,2] [17] [] t230242 = true := by
  decide +kernel
def t230241 : CertTree := (.conflictDup 3 5 7 9)
theorem t230241_ok : checkTreeNode 11 72 18 [6,9,1,13,7,4,8,17,3,2] [] [] t230241 = true := by
  decide +kernel
def t230240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230240_ok : checkTreeNode 11 72 18 [6,9,1,13,7,4,8,0,3,2] [17] [] t230240 = true := by
  decide +kernel
def t229630 : CertTree := (.branch false t230242 [(7,t230243)])
theorem t229630_ok : checkTreeNode 11 72 17 [6,9,1,13,8,4,7,0,3,2] [] [] t229630 = true := by
  dsimp only [t229630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230242_ok,t230243_ok]
  decide +kernel
def t229629 : CertTree := (.branch false t230240 [(7,t230241)])
theorem t229629_ok : checkTreeNode 11 72 17 [6,9,1,13,7,4,8,0,3,2] [] [] t229629 = true := by
  dsimp only [t229629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230240_ok,t230241_ok]
  decide +kernel
def t228067 : CertTree := (.advance 0 3 t229630)
theorem t228067_ok : checkTreeNode 11 72 16 [6,9,1,13,8,4,7,0,3,2] [] [] t228067 = true := by
  dsimp only [t228067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229630_ok]
  decide +kernel
def t228066 : CertTree := (.advance 0 3 t229629)
theorem t228066_ok : checkTreeNode 11 72 16 [6,9,1,13,7,4,8,0,3,2] [] [] t228066 = true := by
  dsimp only [t228066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229629_ok]
  decide +kernel
def t225005 : CertTree := (.conflictDup 4 6 7 9)
theorem t225005_ok : checkTreeNode 11 72 15 [7,8,1,11,13,4,6,14,3,2] [] [] t225005 = true := by
  decide +kernel
def t225004 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225004_ok : checkTreeNode 11 72 15 [7,8,1,11,13,4,6,0,3,2] [14] [] t225004 = true := by
  decide +kernel
def t225003 : CertTree := (.advance 0 2 t228067)
theorem t225003_ok : checkTreeNode 11 72 15 [6,9,1,13,8,4,7,0,3,2] [] [] t225003 = true := by
  dsimp only [t225003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228067_ok]
  decide +kernel
def t225002 : CertTree := (.advance 0 2 t228066)
theorem t225002_ok : checkTreeNode 11 72 15 [6,9,1,13,7,4,8,0,3,2] [] [] t225002 = true := by
  dsimp only [t225002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228066_ok]
  decide +kernel
def t218197 : CertTree := (.conflictDup 0 3 7 9)
theorem t218197_ok : checkTreeNode 11 72 14 [7,8,1,11,0,4,6,13,3,2] [] [] t218197 = true := by
  decide +kernel
def t218196 : CertTree := (.branch false t225004 [(7,t225005)])
theorem t218196_ok : checkTreeNode 11 72 14 [7,8,1,11,13,4,6,0,3,2] [] [] t218196 = true := by
  dsimp only [t218196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225004_ok,t225005_ok]
  decide +kernel
def t218195 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218195_ok : checkTreeNode 11 72 14 [7,8,1,11,0,4,6,0,3,2] [13] [] t218195 = true := by
  decide +kernel
def t218194 : CertTree := (.conflictDup 3 6 6 9)
theorem t218194_ok : checkTreeNode 11 72 14 [6,0,1,8,11,4,13,7,3,2] [] [] t218194 = true := by
  decide +kernel
def t218193 : CertTree := (.conflictDup 0 2 3 5)
theorem t218193_ok : checkTreeNode 11 72 14 [6,13,1,8,11,4,0,7,3,2] [] [] t218193 = true := by
  decide +kernel
def t218192 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t218192_ok : checkTreeNode 11 72 14 [6,0,1,8,11,4,0,7,3,2] [13] [] t218192 = true := by
  decide +kernel
def t218191 : CertTree := (.conflictDup 0 3 7 9)
theorem t218191_ok : checkTreeNode 11 72 14 [6,9,1,0,8,4,7,13,3,2] [] [] t218191 = true := by
  decide +kernel
def t218190 : CertTree := (.advance 2 4 t225003)
theorem t218190_ok : checkTreeNode 11 72 14 [6,9,1,13,8,4,7,0,3,2] [] [] t218190 = true := by
  dsimp only [t218190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225003_ok]
  decide +kernel
def t218189 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t218189_ok : checkTreeNode 11 72 14 [6,9,1,0,8,4,7,0,3,2] [13] [] t218189 = true := by
  decide +kernel
def t218188 : CertTree := (.conflictDup 0 3 7 9)
theorem t218188_ok : checkTreeNode 11 72 14 [6,9,1,0,7,4,8,13,3,2] [] [] t218188 = true := by
  decide +kernel
def t218187 : CertTree := (.advance 2 4 t225002)
theorem t218187_ok : checkTreeNode 11 72 14 [6,9,1,13,7,4,8,0,3,2] [] [] t218187 = true := by
  dsimp only [t218187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225002_ok]
  decide +kernel
def t218186 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t218186_ok : checkTreeNode 11 72 14 [6,9,1,0,7,4,8,0,3,2] [13] [] t218186 = true := by
  decide +kernel
def t203887 : CertTree := (.branch false t218195 [(4,t218196),(7,t218197)])
theorem t203887_ok : checkTreeNode 11 72 13 [7,8,1,11,0,4,6,0,3,2] [] [] t203887 = true := by
  dsimp only [t203887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218195_ok,t218196_ok,t218197_ok]
  decide +kernel
def t203886 : CertTree := (.branch false t218192 [(1,t218193),(6,t218194)])
theorem t203886_ok : checkTreeNode 11 72 13 [6,0,1,8,11,4,0,7,3,2] [] [] t203886 = true := by
  dsimp only [t203886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218192_ok,t218193_ok,t218194_ok]
  decide +kernel
def t203885 : CertTree := (.branch false t218189 [(3,t218190),(7,t218191)])
theorem t203885_ok : checkTreeNode 11 72 13 [6,9,1,0,8,4,7,0,3,2] [] [] t203885 = true := by
  dsimp only [t203885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218189_ok,t218190_ok,t218191_ok]
  decide +kernel
def t203884 : CertTree := (.branch false t218186 [(3,t218187),(7,t218188)])
theorem t203884_ok : checkTreeNode 11 72 13 [6,9,1,0,7,4,8,0,3,2] [] [] t203884 = true := by
  dsimp only [t203884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218186_ok,t218187_ok,t218188_ok]
  decide +kernel
def t203883 : CertTree := (.conflictDup 0 3 7 10)
theorem t203883_ok : checkTreeNode 11 72 13 [6,10,1,7,0,4,9,12,3,2] [] [] t203883 = true := by
  decide +kernel
def t203882 : CertTree := (.conflictDup 0 2 4 6)
theorem t203882_ok : checkTreeNode 11 72 13 [6,10,1,7,12,4,9,0,3,2] [] [] t203882 = true := by
  decide +kernel
def t203881 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203881_ok : checkTreeNode 11 72 13 [6,10,1,7,0,4,9,0,3,2] [12] [] t203881 = true := by
  decide +kernel
def t178130 : CertTree := (.conflictDup 0 3 7 10)
theorem t178130_ok : checkTreeNode 11 72 12 [7,8,1,0,0,4,6,11,3,2] [] [] t178130 = true := by
  decide +kernel
def t178129 : CertTree := (.conflictDup 0 2 4 6)
theorem t178129_ok : checkTreeNode 11 72 12 [7,8,1,0,11,4,6,0,3,2] [] [] t178129 = true := by
  decide +kernel
def t178128 : CertTree := (.advance 2 4 t203887)
theorem t178128_ok : checkTreeNode 11 72 12 [7,8,1,11,0,4,6,0,3,2] [] [] t178128 = true := by
  dsimp only [t178128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203887_ok]
  decide +kernel
def t178127 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t178127_ok : checkTreeNode 11 72 12 [7,8,1,0,0,4,6,0,3,2] [11] [] t178127 = true := by
  decide +kernel
def t178126 : CertTree := (.conflictDup 0 2 7 10)
theorem t178126_ok : checkTreeNode 11 72 12 [9,7,1,0,6,4,0,11,3,2] [] [] t178126 = true := by
  decide +kernel
def t178125 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902)] [])
theorem t178125_ok : checkTreeNode 11 72 12 [9,7,1,0,6,4,11,0,3,2] [] [] t178125 = true := by
  decide +kernel
def t178124 : CertTree := (.conflictDup 0 3 3 5)
theorem t178124_ok : checkTreeNode 11 72 12 [9,7,1,11,6,4,0,0,3,2] [] [] t178124 = true := by
  decide +kernel
def t178123 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t178123_ok : checkTreeNode 11 72 12 [9,7,1,0,6,4,0,0,3,2] [11] [] t178123 = true := by
  decide +kernel
def t178122 : CertTree := (.conflictDup 0 3 7 10)
theorem t178122_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,0,11,3,2] [] [] t178122 = true := by
  decide +kernel
def t178121 : CertTree := (.conflictDup 0 2 5 7)
theorem t178121_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,11,0,3,2] [] [] t178121 = true := by
  decide +kernel
def t178120 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t178120_ok : checkTreeNode 11 72 12 [7,8,1,11,6,4,0,0,3,2] [] [] t178120 = true := by
  decide +kernel
def t178119 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t178119_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,0,0,3,2] [11] [] t178119 = true := by
  decide +kernel
def t178118 : CertTree := (.conflictDup 0 3 7 10)
theorem t178118_ok : checkTreeNode 11 72 12 [9,6,1,0,10,4,8,11,3,2] [] [] t178118 = true := by
  decide +kernel
def t178117 : CertTree := (.conflictDup 2 4 5 7)
theorem t178117_ok : checkTreeNode 11 72 12 [9,6,1,11,10,4,8,0,3,2] [] [] t178117 = true := by
  decide +kernel
def t178116 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178116_ok : checkTreeNode 11 72 12 [9,6,1,0,10,4,8,0,3,2] [11] [] t178116 = true := by
  decide +kernel
def t178115 : CertTree := (.conflictDup 0 3 7 10)
theorem t178115_ok : checkTreeNode 11 72 12 [9,6,1,0,8,4,10,11,3,2] [] [] t178115 = true := by
  decide +kernel
def t178114 : CertTree := (.conflictDup 2 4 4 6)
theorem t178114_ok : checkTreeNode 11 72 12 [9,6,1,11,8,4,10,0,3,2] [] [] t178114 = true := by
  decide +kernel
def t178113 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178113_ok : checkTreeNode 11 72 12 [9,6,1,0,8,4,10,0,3,2] [11] [] t178113 = true := by
  decide +kernel
def t178112 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t178112_ok : checkTreeNode 11 72 12 [6,0,1,8,0,4,11,7,3,2] [] [] t178112 = true := by
  decide +kernel
def t178111 : CertTree := (.advance 7 10 t203886)
theorem t178111_ok : checkTreeNode 11 72 12 [6,0,1,8,11,4,0,7,3,2] [] [] t178111 = true := by
  dsimp only [t178111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203886_ok]
  decide +kernel
def t178110 : CertTree := (.conflictDup 1 3 7 10)
theorem t178110_ok : checkTreeNode 11 72 12 [6,11,1,8,0,4,0,7,3,2] [] [] t178110 = true := by
  decide +kernel
def t178109 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t178109_ok : checkTreeNode 11 72 12 [6,0,1,8,0,4,0,7,3,2] [11] [] t178109 = true := by
  decide +kernel
def t178108 : CertTree := (.advance 4 6 t203885)
theorem t178108_ok : checkTreeNode 11 72 12 [6,9,1,0,8,4,7,0,3,2] [] [] t178108 = true := by
  dsimp only [t178108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203885_ok]
  decide +kernel
def t178107 : CertTree := (.advance 5 7 t203884)
theorem t178107_ok : checkTreeNode 11 72 12 [6,9,1,0,7,4,8,0,3,2] [] [] t178107 = true := by
  dsimp only [t178107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203884_ok]
  decide +kernel
def t178106 : CertTree := (.branch false t203881 [(4,t203882),(7,t203883)])
theorem t178106_ok : checkTreeNode 11 72 12 [6,10,1,7,0,4,9,0,3,2] [] [] t178106 = true := by
  dsimp only [t178106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203881_ok,t203882_ok,t203883_ok]
  decide +kernel
def t178105 : CertTree := (.conflictDup 0 3 7 10)
theorem t178105_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,0,11,3,2] [] [] t178105 = true := by
  decide +kernel
def t178104 : CertTree := (.conflictDup 0 2 5 7)
theorem t178104_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,11,0,3,2] [] [] t178104 = true := by
  decide +kernel
def t178103 : CertTree := (.conflictDup 0 2 4 6)
theorem t178103_ok : checkTreeNode 11 72 12 [6,9,1,7,11,4,0,0,3,2] [] [] t178103 = true := by
  decide +kernel
def t178102 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t178102_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,0,0,3,2] [11] [] t178102 = true := by
  decide +kernel
def t144210 : CertTree := (.branch false t178127 [(3,t178128),(4,t178129),(7,t178130)])
theorem t144210_ok : checkTreeNode 11 72 11 [7,8,1,0,0,4,6,0,3,2] [] [] t144210 = true := by
  dsimp only [t144210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178127_ok,t178128_ok,t178129_ok,t178130_ok]
  decide +kernel
def t144209 : CertTree := (.branch false t178123 [(3,t178124),(6,t178125),(7,t178126)])
theorem t144209_ok : checkTreeNode 11 72 11 [9,7,1,0,6,4,0,0,3,2] [] [] t144209 = true := by
  dsimp only [t144209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178123_ok,t178124_ok,t178125_ok,t178126_ok]
  decide +kernel
def t144208 : CertTree := (.branch false t178119 [(3,t178120),(6,t178121),(7,t178122)])
theorem t144208_ok : checkTreeNode 11 72 11 [7,8,1,0,6,4,0,0,3,2] [] [] t144208 = true := by
  dsimp only [t144208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178119_ok,t178120_ok,t178121_ok,t178122_ok]
  decide +kernel
def t144207 : CertTree := (.conflictDup 0 2 7 10)
theorem t144207_ok : checkTreeNode 11 72 11 [9,6,1,0,0,4,8,10,3,2] [] [] t144207 = true := by
  decide +kernel
def t144206 : CertTree := (.branch false t178116 [(3,t178117),(7,t178118)])
theorem t144206_ok : checkTreeNode 11 72 11 [9,6,1,0,10,4,8,0,3,2] [] [] t144206 = true := by
  dsimp only [t144206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178116_ok,t178117_ok,t178118_ok]
  decide +kernel
def t144205 : CertTree := (.dual 10000 [(3333,p 0xa420314a),(3334,p 0x294a)] [])
theorem t144205_ok : checkTreeNode 11 72 11 [9,6,1,10,0,4,8,0,3,2] [] [] t144205 = true := by
  decide +kernel
def t144204 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144204_ok : checkTreeNode 11 72 11 [9,6,1,0,0,4,8,0,3,2] [10] [] t144204 = true := by
  decide +kernel
def t144203 : CertTree := (.conflictDup 0 2 7 10)
theorem t144203_ok : checkTreeNode 11 72 11 [9,6,1,0,8,4,0,10,3,2] [] [] t144203 = true := by
  decide +kernel
def t144202 : CertTree := (.branch false t178113 [(3,t178114),(7,t178115)])
theorem t144202_ok : checkTreeNode 11 72 11 [9,6,1,0,8,4,10,0,3,2] [] [] t144202 = true := by
  dsimp only [t144202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178113_ok,t178114_ok,t178115_ok]
  decide +kernel
def t144201 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t144201_ok : checkTreeNode 11 72 11 [9,6,1,10,8,4,0,0,3,2] [] [] t144201 = true := by
  decide +kernel
def t144200 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144200_ok : checkTreeNode 11 72 11 [9,6,1,0,8,4,0,0,3,2] [10] [] t144200 = true := by
  decide +kernel
def t144199 : CertTree := (.conflictDup 0 3 7 10)
theorem t144199_ok : checkTreeNode 11 72 11 [8,6,1,0,0,4,9,10,3,2] [] [] t144199 = true := by
  decide +kernel
def t144198 : CertTree := (.conflictDup 0 2 4 6)
theorem t144198_ok : checkTreeNode 11 72 11 [8,6,1,0,10,4,9,0,3,2] [] [] t144198 = true := by
  decide +kernel
def t144197 : CertTree := (.dual 10000 [(3333,p 0xa420314a),(3334,p 0x294a)] [])
theorem t144197_ok : checkTreeNode 11 72 11 [8,6,1,10,0,4,9,0,3,2] [] [] t144197 = true := by
  decide +kernel
def t144196 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144196_ok : checkTreeNode 11 72 11 [8,6,1,0,0,4,9,0,3,2] [10] [] t144196 = true := by
  decide +kernel
def t144195 : CertTree := (.conflictDup 0 3 7 10)
theorem t144195_ok : checkTreeNode 11 72 11 [8,6,1,0,9,4,0,10,3,2] [] [] t144195 = true := by
  decide +kernel
def t144194 : CertTree := (.conflictDup 0 2 5 7)
theorem t144194_ok : checkTreeNode 11 72 11 [8,6,1,0,9,4,10,0,3,2] [] [] t144194 = true := by
  decide +kernel
def t144193 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t144193_ok : checkTreeNode 11 72 11 [8,6,1,10,9,4,0,0,3,2] [] [] t144193 = true := by
  decide +kernel
def t144192 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144192_ok : checkTreeNode 11 72 11 [8,6,1,0,9,4,0,0,3,2] [10] [] t144192 = true := by
  decide +kernel
def t144191 : CertTree := (.branch false t178109 [(1,t178110),(4,t178111),(6,t178112)])
theorem t144191_ok : checkTreeNode 11 72 11 [6,0,1,8,0,4,0,7,3,2] [] [] t144191 = true := by
  dsimp only [t144191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178109_ok,t178110_ok,t178111_ok,t178112_ok]
  decide +kernel
def t144190 : CertTree := (.advance 5 7 t178108)
theorem t144190_ok : checkTreeNode 11 72 11 [6,9,1,0,8,4,7,0,3,2] [] [] t144190 = true := by
  dsimp only [t144190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178108_ok]
  decide +kernel
def t144189 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144189_ok : checkTreeNode 11 72 11 [6,0,1,8,0,4,7,10,3,2] [] [] t144189 = true := by
  decide +kernel
def t144188 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144188_ok : checkTreeNode 11 72 11 [6,0,1,8,10,4,7,0,3,2] [] [] t144188 = true := by
  decide +kernel
def t144187 : CertTree := (.conflictDup 1 3 5 7)
theorem t144187_ok : checkTreeNode 11 72 11 [6,10,1,8,0,4,7,0,3,2] [] [] t144187 = true := by
  decide +kernel
def t144186 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144186_ok : checkTreeNode 11 72 11 [6,0,1,8,0,4,7,0,3,2] [10] [] t144186 = true := by
  decide +kernel
def t144185 : CertTree := (.conflictDup 0 3 7 10)
theorem t144185_ok : checkTreeNode 11 72 11 [6,8,1,0,0,4,7,10,3,2] [] [] t144185 = true := by
  decide +kernel
def t144184 : CertTree := (.conflictDup 0 2 4 6)
theorem t144184_ok : checkTreeNode 11 72 11 [6,8,1,0,10,4,7,0,3,2] [] [] t144184 = true := by
  decide +kernel
def t144183 : CertTree := (.conflictDup 2 4 5 7)
theorem t144183_ok : checkTreeNode 11 72 11 [6,8,1,10,0,4,7,0,3,2] [] [] t144183 = true := by
  decide +kernel
def t144182 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144182_ok : checkTreeNode 11 72 11 [6,8,1,0,0,4,7,0,3,2] [10] [] t144182 = true := by
  decide +kernel
def t144181 : CertTree := (.advance 4 6 t178107)
theorem t144181_ok : checkTreeNode 11 72 11 [6,9,1,0,7,4,8,0,3,2] [] [] t144181 = true := by
  dsimp only [t144181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178107_ok]
  decide +kernel
def t144180 : CertTree := (.conflictDup 0 3 7 10)
theorem t144180_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,0,10,3,2] [] [] t144180 = true := by
  decide +kernel
def t144179 : CertTree := (.conflictDup 0 2 5 7)
theorem t144179_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,10,0,3,2] [] [] t144179 = true := by
  decide +kernel
def t144178 : CertTree := (.conflictDup 2 4 4 6)
theorem t144178_ok : checkTreeNode 11 72 11 [6,8,1,10,7,4,0,0,3,2] [] [] t144178 = true := by
  decide +kernel
def t144177 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144177_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,0,0,3,2] [10] [] t144177 = true := by
  decide +kernel
def t144176 : CertTree := (.conflictDup 5 7 7 10)
theorem t144176_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,10,9,3,2] [] [] t144176 = true := by
  decide +kernel
def t144175 : CertTree := (.conflictDup 4 6 7 10)
theorem t144175_ok : checkTreeNode 11 72 11 [6,0,1,7,10,4,0,9,3,2] [] [] t144175 = true := by
  decide +kernel
def t144174 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t144174_ok : checkTreeNode 11 72 11 [6,10,1,7,0,4,0,9,3,2] [] [] t144174 = true := by
  decide +kernel
def t144173 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144173_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,0,9,3,2] [10] [] t144173 = true := by
  decide +kernel
def t144172 : CertTree := (.conflictDup 5 7 7 9)
theorem t144172_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,9,10,3,2] [] [] t144172 = true := by
  decide +kernel
def t144171 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144171_ok : checkTreeNode 11 72 11 [6,0,1,7,10,4,9,0,3,2] [] [] t144171 = true := by
  decide +kernel
def t144170 : CertTree := (.advance 1 3 t178106)
theorem t144170_ok : checkTreeNode 11 72 11 [6,10,1,7,0,4,9,0,3,2] [] [] t144170 = true := by
  dsimp only [t144170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178106_ok]
  decide +kernel
def t144169 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144169_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,9,0,3,2] [10] [] t144169 = true := by
  decide +kernel
def t144168 : CertTree := (.branch false t178102 [(4,t178103),(6,t178104),(7,t178105)])
theorem t144168_ok : checkTreeNode 11 72 11 [6,9,1,7,0,4,0,0,3,2] [] [] t144168 = true := by
  dsimp only [t144168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178102_ok,t178103_ok,t178104_ok,t178105_ok]
  decide +kernel
def t104807 : CertTree := (.advance 5 7 t144210)
theorem t104807_ok : checkTreeNode 11 72 10 [7,8,1,0,0,4,6,0,3,2] [] [] t104807 = true := by
  dsimp only [t104807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144210_ok]
  decide +kernel
def t104806 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c830c410d),(715,p 0x7),(3571,p 0x3)] [])
theorem t104806_ok : checkTreeNode 11 72 10 [0,7,1,0,6,4,0,9,3,2] [] [] t104806 = true := by
  decide +kernel
def t104805 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t104805_ok : checkTreeNode 11 72 10 [0,7,1,0,6,4,9,0,3,2] [] [] t104805 = true := by
  decide +kernel
def t104804 : CertTree := (.conflictDup 2 4 4 6)
theorem t104804_ok : checkTreeNode 11 72 10 [0,7,1,9,6,4,0,0,3,2] [] [] t104804 = true := by
  decide +kernel
def t104803 : CertTree := (.advance 4 6 t144209)
theorem t104803_ok : checkTreeNode 11 72 10 [9,7,1,0,6,4,0,0,3,2] [] [] t104803 = true := by
  dsimp only [t104803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144209_ok]
  decide +kernel
def t104802 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t104802_ok : checkTreeNode 11 72 10 [0,7,1,0,6,4,0,0,3,2] [9] [] t104802 = true := by
  decide +kernel
def t104801 : CertTree := (.conflictDup 5 7 7 10)
theorem t104801_ok : checkTreeNode 11 72 10 [7,0,1,0,6,4,9,8,3,2] [] [] t104801 = true := by
  decide +kernel
def t104800 : CertTree := (.conflictDup 2 4 4 6)
theorem t104800_ok : checkTreeNode 11 72 10 [7,0,1,9,6,4,0,8,3,2] [] [] t104800 = true := by
  decide +kernel
def t104799 : CertTree := (.conflictDup 1 3 4 6)
theorem t104799_ok : checkTreeNode 11 72 10 [7,9,1,0,6,4,0,8,3,2] [] [] t104799 = true := by
  decide +kernel
def t104798 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104798_ok : checkTreeNode 11 72 10 [7,0,1,0,6,4,0,8,3,2] [9] [] t104798 = true := by
  decide +kernel
def t104797 : CertTree := (.advance 4 6 t144208)
theorem t104797_ok : checkTreeNode 11 72 10 [7,8,1,0,6,4,0,0,3,2] [] [] t104797 = true := by
  dsimp only [t104797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144208_ok]
  decide +kernel
def t104796 : CertTree := (.conflictDup 5 7 7 9)
theorem t104796_ok : checkTreeNode 11 72 10 [0,6,1,0,0,4,8,9,3,2] [] [] t104796 = true := by
  decide +kernel
def t104795 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t104795_ok : checkTreeNode 11 72 10 [0,6,1,0,9,4,8,0,3,2] [] [] t104795 = true := by
  decide +kernel
def t104794 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a30a510b),(2,p 0x15290710830f18a40a5189),(2,p 0xa42068a5207),(1,p 0xa5285),(9,p 0x3)] [])
theorem t104794_ok : checkTreeNode 11 72 10 [0,6,1,9,0,4,8,0,3,2] [] [] t104794 = true := by
  decide +kernel
def t104793 : CertTree := (.branch false t144204 [(3,t144205),(4,t144206),(7,t144207)])
theorem t104793_ok : checkTreeNode 11 72 10 [9,6,1,0,0,4,8,0,3,2] [] [] t104793 = true := by
  dsimp only [t104793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144204_ok,t144205_ok,t144206_ok,t144207_ok]
  decide +kernel
def t104792 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t104792_ok : checkTreeNode 11 72 10 [0,6,1,0,0,4,8,0,3,2] [9] [] t104792 = true := by
  decide +kernel
def t104791 : CertTree := (.conflictDup 4 6 7 9)
theorem t104791_ok : checkTreeNode 11 72 10 [0,6,1,0,8,4,0,9,3,2] [] [] t104791 = true := by
  decide +kernel
def t104790 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t104790_ok : checkTreeNode 11 72 10 [0,6,1,0,8,4,9,0,3,2] [] [] t104790 = true := by
  decide +kernel
def t104789 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t104789_ok : checkTreeNode 11 72 10 [0,6,1,9,8,4,0,0,3,2] [] [] t104789 = true := by
  decide +kernel
def t104788 : CertTree := (.branch false t144200 [(3,t144201),(6,t144202),(7,t144203)])
theorem t104788_ok : checkTreeNode 11 72 10 [9,6,1,0,8,4,0,0,3,2] [] [] t104788 = true := by
  dsimp only [t104788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144200_ok,t144201_ok,t144202_ok,t144203_ok]
  decide +kernel
def t104787 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t104787_ok : checkTreeNode 11 72 10 [0,6,1,0,8,4,0,0,3,2] [9] [] t104787 = true := by
  decide +kernel
def t104786 : CertTree := (.conflictDup 0 2 7 10)
theorem t104786_ok : checkTreeNode 11 72 10 [8,6,1,0,0,4,0,9,3,2] [] [] t104786 = true := by
  decide +kernel
def t104785 : CertTree := (.branch false t144196 [(3,t144197),(4,t144198),(7,t144199)])
theorem t104785_ok : checkTreeNode 11 72 10 [8,6,1,0,0,4,9,0,3,2] [] [] t104785 = true := by
  dsimp only [t104785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144196_ok,t144197_ok,t144198_ok,t144199_ok]
  decide +kernel
def t104784 : CertTree := (.branch false t144192 [(3,t144193),(6,t144194),(7,t144195)])
theorem t104784_ok : checkTreeNode 11 72 10 [8,6,1,0,9,4,0,0,3,2] [] [] t104784 = true := by
  dsimp only [t104784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144192_ok,t144193_ok,t144194_ok,t144195_ok]
  decide +kernel
def t104783 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t104783_ok : checkTreeNode 11 72 10 [8,6,1,9,0,4,0,0,3,2] [] [] t104783 = true := by
  decide +kernel
def t104782 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t104782_ok : checkTreeNode 11 72 10 [8,6,1,0,0,4,0,0,3,2] [9] [] t104782 = true := by
  decide +kernel
def t104781 : CertTree := (.advance 7 9 t144191)
theorem t104781_ok : checkTreeNode 11 72 10 [6,0,1,8,0,4,0,7,3,2] [] [] t104781 = true := by
  dsimp only [t104781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144191_ok]
  decide +kernel
def t104780 : CertTree := (.conflictDup 4 6 7 9)
theorem t104780_ok : checkTreeNode 11 72 10 [6,0,1,0,8,4,7,9,3,2] [] [] t104780 = true := by
  decide +kernel
def t104779 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104779_ok : checkTreeNode 11 72 10 [6,0,1,9,8,4,7,0,3,2] [] [] t104779 = true := by
  decide +kernel
def t104778 : CertTree := (.advance 1 3 t144190)
theorem t104778_ok : checkTreeNode 11 72 10 [6,9,1,0,8,4,7,0,3,2] [] [] t104778 = true := by
  dsimp only [t104778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144190_ok]
  decide +kernel
def t104777 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104777_ok : checkTreeNode 11 72 10 [6,0,1,0,8,4,7,0,3,2] [9] [] t104777 = true := by
  decide +kernel
def t104776 : CertTree := (.branch false t144186 [(1,t144187),(4,t144188),(7,t144189)])
theorem t104776_ok : checkTreeNode 11 72 10 [6,0,1,8,0,4,7,0,3,2] [] [] t104776 = true := by
  dsimp only [t104776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144186_ok,t144187_ok,t144188_ok,t144189_ok]
  decide +kernel
def t104775 : CertTree := (.branch false t144182 [(3,t144183),(4,t144184),(7,t144185)])
theorem t104775_ok : checkTreeNode 11 72 10 [6,8,1,0,0,4,7,0,3,2] [] [] t104775 = true := by
  dsimp only [t104775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144182_ok,t144183_ok,t144184_ok,t144185_ok]
  decide +kernel
def t104774 : CertTree := (.conflictDup 5 7 7 9)
theorem t104774_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,8,9,3,2] [] [] t104774 = true := by
  decide +kernel
def t104773 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104773_ok : checkTreeNode 11 72 10 [6,0,1,9,7,4,8,0,3,2] [] [] t104773 = true := by
  decide +kernel
def t104772 : CertTree := (.advance 1 3 t144181)
theorem t104772_ok : checkTreeNode 11 72 10 [6,9,1,0,7,4,8,0,3,2] [] [] t104772 = true := by
  dsimp only [t104772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144181_ok]
  decide +kernel
def t104771 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104771_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,8,0,3,2] [9] [] t104771 = true := by
  decide +kernel
def t104770 : CertTree := (.branch false t144177 [(3,t144178),(6,t144179),(7,t144180)])
theorem t104770_ok : checkTreeNode 11 72 10 [6,8,1,0,7,4,0,0,3,2] [] [] t104770 = true := by
  dsimp only [t104770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144177_ok,t144178_ok,t144179_ok,t144180_ok]
  decide +kernel
def t104769 : CertTree := (.branch false t144173 [(1,t144174),(4,t144175),(6,t144176)])
theorem t104769_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,0,9,3,2] [] [] t104769 = true := by
  dsimp only [t104769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144173_ok,t144174_ok,t144175_ok,t144176_ok]
  decide +kernel
def t104768 : CertTree := (.branch false t144169 [(1,t144170),(4,t144171),(7,t144172)])
theorem t104768_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,9,0,3,2] [] [] t104768 = true := by
  dsimp only [t104768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144169_ok,t144170_ok,t144171_ok,t144172_ok]
  decide +kernel
def t104767 : CertTree := (.dual 10000 [(333,p 0x2aa94730839439c81ce31a3082),(667,p 0xaaa41cc1ce5122082),(667,p 0x54f1ce60e1882)] [])
theorem t104767_ok : checkTreeNode 11 72 10 [6,0,1,7,9,4,0,0,3,2] [] [] t104767 = true := by
  decide +kernel
def t104766 : CertTree := (.advance 1 3 t144168)
theorem t104766_ok : checkTreeNode 11 72 10 [6,9,1,7,0,4,0,0,3,2] [] [] t104766 = true := by
  dsimp only [t104766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144168_ok]
  decide +kernel
def t104765 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104765_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,0,0,3,2] [9] [] t104765 = true := by
  decide +kernel
def t104764 : CertTree := (.conflictDup 0 3 7 10)
theorem t104764_ok : checkTreeNode 11 72 10 [6,7,1,0,0,4,0,9,3,2] [] [] t104764 = true := by
  decide +kernel
def t104763 : CertTree := (.conflictDup 0 2 5 7)
theorem t104763_ok : checkTreeNode 11 72 10 [6,7,1,0,0,4,9,0,3,2] [] [] t104763 = true := by
  decide +kernel
def t104762 : CertTree := (.conflictDup 0 2 4 6)
theorem t104762_ok : checkTreeNode 11 72 10 [6,7,1,0,9,4,0,0,3,2] [] [] t104762 = true := by
  decide +kernel
def t104761 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t104761_ok : checkTreeNode 11 72 10 [6,7,1,9,0,4,0,0,3,2] [] [] t104761 = true := by
  decide +kernel
def t104760 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t104760_ok : checkTreeNode 11 72 10 [6,7,1,0,0,4,0,0,3,2] [9] [] t104760 = true := by
  decide +kernel
def t65887 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65887_ok : checkTreeNode 11 72 9 [7,0,1,0,0,4,6,8,3,2] [] [] t65887 = true := by
  decide +kernel
def t65886 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t65886_ok : checkTreeNode 11 72 9 [7,0,1,0,8,4,6,0,3,2] [] [] t65886 = true := by
  decide +kernel
def t65885 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65885_ok : checkTreeNode 11 72 9 [7,0,1,8,0,4,6,0,3,2] [] [] t65885 = true := by
  decide +kernel
def t65884 : CertTree := (.advance 1 3 t104807)
theorem t65884_ok : checkTreeNode 11 72 9 [7,8,1,0,0,4,6,0,3,2] [] [] t65884 = true := by
  dsimp only [t65884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104807_ok]
  decide +kernel
def t65883 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65883_ok : checkTreeNode 11 72 9 [7,0,1,0,0,4,6,0,3,2] [8] [] t65883 = true := by
  decide +kernel
def t65882 : CertTree := (.branch false t104802 [(0,t104803),(3,t104804),(6,t104805),(7,t104806)])
theorem t65882_ok : checkTreeNode 11 72 9 [0,7,1,0,6,4,0,0,3,2] [] [] t65882 = true := by
  dsimp only [t65882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104802_ok,t104803_ok,t104804_ok,t104805_ok,t104806_ok]
  decide +kernel
def t65881 : CertTree := (.branch false t104798 [(1,t104799),(3,t104800),(6,t104801)])
theorem t65881_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,0,8,3,2] [] [] t65881 = true := by
  dsimp only [t65881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104798_ok,t104799_ok,t104800_ok,t104801_ok]
  decide +kernel
def t65880 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t65880_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,8,0,3,2] [] [] t65880 = true := by
  decide +kernel
def t65879 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65879_ok : checkTreeNode 11 72 9 [7,0,1,8,6,4,0,0,3,2] [] [] t65879 = true := by
  decide +kernel
def t65878 : CertTree := (.advance 1 3 t104797)
theorem t65878_ok : checkTreeNode 11 72 9 [7,8,1,0,6,4,0,0,3,2] [] [] t65878 = true := by
  dsimp only [t65878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104797_ok]
  decide +kernel
def t65877 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65877_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,0,0,3,2] [8] [] t65877 = true := by
  decide +kernel
def t65876 : CertTree := (.dual 10004 [(455,p 0x2a51cc44d18830c4109),(2727,p 0xf1ce61a4884187)] [])
theorem t65876_ok : checkTreeNode 11 72 9 [0,6,1,0,0,4,0,8,3,2] [] [] t65876 = true := by
  decide +kernel
def t65875 : CertTree := (.branch false t104792 [(0,t104793),(3,t104794),(4,t104795),(7,t104796)])
theorem t65875_ok : checkTreeNode 11 72 9 [0,6,1,0,0,4,8,0,3,2] [] [] t65875 = true := by
  dsimp only [t65875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104792_ok,t104793_ok,t104794_ok,t104795_ok,t104796_ok]
  decide +kernel
def t65874 : CertTree := (.branch false t104787 [(0,t104788),(3,t104789),(6,t104790),(7,t104791)])
theorem t65874_ok : checkTreeNode 11 72 9 [0,6,1,0,8,4,0,0,3,2] [] [] t65874 = true := by
  dsimp only [t65874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104787_ok,t104788_ok,t104789_ok,t104790_ok,t104791_ok]
  decide +kernel
def t65873 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t65873_ok : checkTreeNode 11 72 9 [0,6,1,8,0,4,0,0,3,2] [] [] t65873 = true := by
  decide +kernel
def t65872 : CertTree := (.branch false t104782 [(3,t104783),(4,t104784),(6,t104785),(7,t104786)])
theorem t65872_ok : checkTreeNode 11 72 9 [8,6,1,0,0,4,0,0,3,2] [] [] t65872 = true := by
  dsimp only [t65872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104782_ok,t104783_ok,t104784_ok,t104785_ok,t104786_ok]
  decide +kernel
def t65871 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f18830a410b),(2,p 0xaaa41cc3cd1483084109),(2,p 0x153c739868a4207),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t65871_ok : checkTreeNode 11 72 9 [0,6,1,0,0,4,0,0,3,2] [8] [] t65871 = true := by
  decide +kernel
def t65870 : CertTree := (.conflictDup 5 7 7 10)
theorem t65870_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,8,7,3,2] [] [] t65870 = true := by
  decide +kernel
def t65869 : CertTree := (.conflictDup 4 6 7 10)
theorem t65869_ok : checkTreeNode 11 72 9 [6,0,1,0,8,4,0,7,3,2] [] [] t65869 = true := by
  decide +kernel
def t65868 : CertTree := (.advance 2 4 t104781)
theorem t65868_ok : checkTreeNode 11 72 9 [6,0,1,8,0,4,0,7,3,2] [] [] t65868 = true := by
  dsimp only [t65868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104781_ok]
  decide +kernel
def t65867 : CertTree := (.dual 8 [(1,p 0x88e730d24420c2104),(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108),(1,p 0x1ce71a2108)] [])
theorem t65867_ok : checkTreeNode 11 72 9 [6,8,1,0,0,4,0,7,3,2] [] [] t65867 = true := by
  decide +kernel
def t65866 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65866_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,0,7,3,2] [8] [] t65866 = true := by
  decide +kernel
def t65865 : CertTree := (.conflictDup 5 7 7 9)
theorem t65865_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,7,8,3,2] [] [] t65865 = true := by
  decide +kernel
def t65864 : CertTree := (.branch false t104777 [(1,t104778),(3,t104779),(7,t104780)])
theorem t65864_ok : checkTreeNode 11 72 9 [6,0,1,0,8,4,7,0,3,2] [] [] t65864 = true := by
  dsimp only [t65864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104777_ok,t104778_ok,t104779_ok,t104780_ok]
  decide +kernel
def t65863 : CertTree := (.advance 2 4 t104776)
theorem t65863_ok : checkTreeNode 11 72 9 [6,0,1,8,0,4,7,0,3,2] [] [] t65863 = true := by
  dsimp only [t65863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104776_ok]
  decide +kernel
def t65862 : CertTree := (.advance 1 3 t104775)
theorem t65862_ok : checkTreeNode 11 72 9 [6,8,1,0,0,4,7,0,3,2] [] [] t65862 = true := by
  dsimp only [t65862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104775_ok]
  decide +kernel
def t65861 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65861_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,7,0,3,2] [8] [] t65861 = true := by
  decide +kernel
def t65860 : CertTree := (.conflictDup 4 6 7 9)
theorem t65860_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,0,8,3,2] [] [] t65860 = true := by
  decide +kernel
def t65859 : CertTree := (.branch false t104771 [(1,t104772),(3,t104773),(7,t104774)])
theorem t65859_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,8,0,3,2] [] [] t65859 = true := by
  dsimp only [t65859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104771_ok,t104772_ok,t104773_ok,t104774_ok]
  decide +kernel
def t65858 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t65858_ok : checkTreeNode 11 72 9 [6,0,1,8,7,4,0,0,3,2] [] [] t65858 = true := by
  decide +kernel
def t65857 : CertTree := (.advance 1 3 t104770)
theorem t65857_ok : checkTreeNode 11 72 9 [6,8,1,0,7,4,0,0,3,2] [] [] t65857 = true := by
  dsimp only [t65857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104770_ok]
  decide +kernel
def t65856 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65856_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,0,0,3,2] [8] [] t65856 = true := by
  decide +kernel
def t65855 : CertTree := (.branch false t104765 [(1,t104766),(4,t104767),(6,t104768),(7,t104769)])
theorem t65855_ok : checkTreeNode 11 72 9 [6,0,1,7,0,4,0,0,3,2] [] [] t65855 = true := by
  dsimp only [t65855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104765_ok,t104766_ok,t104767_ok,t104768_ok,t104769_ok]
  decide +kernel
def t65854 : CertTree := (.branch false t104760 [(3,t104761),(4,t104762),(6,t104763),(7,t104764)])
theorem t65854_ok : checkTreeNode 11 72 9 [6,7,1,0,0,4,0,0,3,2] [] [] t65854 = true := by
  dsimp only [t65854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104760_ok,t104761_ok,t104762_ok,t104763_ok,t104764_ok]
  decide +kernel
def t34840 : CertTree := (.conflictDup 5 7 7 9)
theorem t34840_ok : checkTreeNode 11 72 8 [0,0,1,0,0,4,6,7,3,2] [] [] t34840 = true := by
  decide +kernel
def t34839 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34839_ok : checkTreeNode 11 72 8 [0,0,1,0,7,4,6,0,3,2] [] [] t34839 = true := by
  decide +kernel
def t34838 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729029462c9),(666,p 0x54a41c420c3c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34838_ok : checkTreeNode 11 72 8 [0,0,1,7,0,4,6,0,3,2] [] [] t34838 = true := by
  decide +kernel
def t34837 : CertTree := (.dual 10001 [(167,p 0x54a41c520c54f1c830c4109),(333,p 0x54a41c520c44f1c830c4109),(167,p 0x54a41c520c44d1883084109),(333,p 0x54a41c520c3cd1883084109),(6000,p 0x3)] [])
theorem t34837_ok : checkTreeNode 11 72 8 [0,7,1,0,0,4,6,0,3,2] [] [] t34837 = true := by
  decide +kernel
def t34836 : CertTree := (.branch false t65883 [(1,t65884),(3,t65885),(4,t65886),(7,t65887)])
theorem t34836_ok : checkTreeNode 11 72 8 [7,0,1,0,0,4,6,0,3,2] [] [] t34836 = true := by
  dsimp only [t34836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65883_ok,t65884_ok,t65885_ok,t65886_ok,t65887_ok]
  decide +kernel
def t34835 : CertTree := (.dual 30 [(1,p 0xa94838a41889e31062cb),(2,p 0xa94838841879a2906249),(2,p 0x29081a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34835_ok : checkTreeNode 11 72 8 [0,0,1,0,0,4,6,0,3,2] [7] [] t34835 = true := by
  decide +kernel
def t34834 : CertTree := (.conflictDup 4 6 7 9)
theorem t34834_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,0,7,3,2] [] [] t34834 = true := by
  decide +kernel
def t34833 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34833_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,7,0,3,2] [] [] t34833 = true := by
  decide +kernel
def t34832 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c82cb),(2,p 0x1554839839ca249),(2,p 0xa9e39cc1c7),(1,p 0x39ce145),(9,p 0x3)] [])
theorem t34832_ok : checkTreeNode 11 72 8 [0,0,1,7,6,4,0,0,3,2] [] [] t34832 = true := by
  decide +kernel
def t34831 : CertTree := (.advance 1 3 t65882)
theorem t34831_ok : checkTreeNode 11 72 8 [0,7,1,0,6,4,0,0,3,2] [] [] t34831 = true := by
  dsimp only [t34831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65882_ok]
  decide +kernel
def t34830 : CertTree := (.branch false t65877 [(1,t65878),(3,t65879),(6,t65880),(7,t65881)])
theorem t34830_ok : checkTreeNode 11 72 8 [7,0,1,0,6,4,0,0,3,2] [] [] t34830 = true := by
  dsimp only [t34830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65877_ok,t65878_ok,t65879_ok,t65880_ok,t65881_ok]
  decide +kernel
def t34829 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t34829_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,0,0,3,2] [7] [] t34829 = true := by
  decide +kernel
def t34828 : CertTree := (.branch false t65871 [(0,t65872),(3,t65873),(4,t65874),(6,t65875),(7,t65876)])
theorem t34828_ok : checkTreeNode 11 72 8 [0,6,1,0,0,4,0,0,3,2] [] [] t34828 = true := by
  dsimp only [t34828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65871_ok,t65872_ok,t65873_ok,t65874_ok,t65875_ok,t65876_ok]
  decide +kernel
def t34827 : CertTree := (.branch false t65866 [(1,t65867),(3,t65868),(4,t65869),(6,t65870)])
theorem t34827_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,0,7,3,2] [] [] t34827 = true := by
  dsimp only [t34827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65866_ok,t65867_ok,t65868_ok,t65869_ok,t65870_ok]
  decide +kernel
def t34826 : CertTree := (.branch false t65861 [(1,t65862),(3,t65863),(4,t65864),(7,t65865)])
theorem t34826_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,7,0,3,2] [] [] t34826 = true := by
  dsimp only [t34826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65861_ok,t65862_ok,t65863_ok,t65864_ok,t65865_ok]
  decide +kernel
def t34825 : CertTree := (.branch false t65856 [(1,t65857),(3,t65858),(6,t65859),(7,t65860)])
theorem t34825_ok : checkTreeNode 11 72 8 [6,0,1,0,7,4,0,0,3,2] [] [] t34825 = true := by
  dsimp only [t34825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65856_ok,t65857_ok,t65858_ok,t65859_ok,t65860_ok]
  decide +kernel
def t34824 : CertTree := (.advance 2 4 t65855)
theorem t34824_ok : checkTreeNode 11 72 8 [6,0,1,7,0,4,0,0,3,2] [] [] t34824 = true := by
  dsimp only [t34824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65855_ok]
  decide +kernel
def t34823 : CertTree := (.advance 1 3 t65854)
theorem t34823_ok : checkTreeNode 11 72 8 [6,7,1,0,0,4,0,0,3,2] [] [] t34823 = true := by
  dsimp only [t34823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65854_ok]
  decide +kernel
def t34822 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34822_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,0,0,3,2] [7] [] t34822 = true := by
  decide +kernel
def t15519 : CertTree := (.dual 9999 [(769,p 0x54a39879a3106247),(769,p 0x3c739869221061c7),(1539,p 0x739c69221061c3)] [])
theorem t15519_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,0,6,3,2] [] [] t15519 = true := by
  decide +kernel
def t15518 : CertTree := (.branch false t34835 [(0,t34836),(1,t34837),(3,t34838),(4,t34839),(7,t34840)])
theorem t15518_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,6,0,3,2] [] [] t15518 = true := by
  dsimp only [t15518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34835_ok,t34836_ok,t34837_ok,t34838_ok,t34839_ok,t34840_ok]
  decide +kernel
def t15517 : CertTree := (.branch false t34829 [(0,t34830),(1,t34831),(3,t34832),(6,t34833),(7,t34834)])
theorem t15517_ok : checkTreeNode 11 72 7 [0,0,1,0,6,4,0,0,3,2] [] [] t15517 = true := by
  dsimp only [t15517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34829_ok,t34830_ok,t34831_ok,t34832_ok,t34833_ok,t34834_ok]
  decide +kernel
def t15516 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t15516_ok : checkTreeNode 11 72 7 [0,0,1,6,0,4,0,0,3,2] [] [] t15516 = true := by
  decide +kernel
def t15515 : CertTree := (.advance 1 3 t34828)
theorem t15515_ok : checkTreeNode 11 72 7 [0,6,1,0,0,4,0,0,3,2] [] [] t15515 = true := by
  dsimp only [t15515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34828_ok]
  decide +kernel
def t15514 : CertTree := (.branch false t34822 [(1,t34823),(3,t34824),(4,t34825),(6,t34826),(7,t34827)])
theorem t15514_ok : checkTreeNode 11 72 7 [6,0,1,0,0,4,0,0,3,2] [] [] t15514 = true := by
  dsimp only [t15514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34822_ok,t34823_ok,t34824_ok,t34825_ok,t34826_ok,t34827_ok]
  decide +kernel
def t15513 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t15513_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,0,0,3,2] [6] [] t15513 = true := by
  decide +kernel
def t5305 : CertTree := (.branch false t15513 [(0,t15514),(1,t15515),(3,t15516),(4,t15517),(6,t15518),(7,t15519)])
theorem t5305_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,0,3,2] [] [] t5305 = true := by
  dsimp only [t5305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15513_ok,t15514_ok,t15515_ok,t15516_ok,t15517_ok,t15518_ok,t15519_ok]
  decide +kernel
def t1406 : CertTree := (.advance 8 10 t5305)
theorem t1406_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,0,0,3,2] [] [] t1406 = true := by
  dsimp only [t1406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5305_ok]
  decide +kernel
end Pure11L72
