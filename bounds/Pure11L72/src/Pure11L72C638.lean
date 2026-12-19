import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228485 : CertTree := (.conflictDup 3 5 7 10)
theorem t228485_ok : checkTreeNode 11 72 17 [1,2,8,16,7,5,9,6,13,4] [] [] t228485 = true := by
  decide +kernel
def t228484 : CertTree := (.dual 1 [] [])
theorem t228484_ok : checkTreeNode 11 72 17 [1,2,8,0,7,5,9,6,13,4] [16] [] t228484 = true := by
  decide +kernel
def t225869 : CertTree := (.branch false t228484 [(3,t228485)])
theorem t225869_ok : checkTreeNode 11 72 16 [1,2,8,0,7,5,9,6,13,4] [] [] t225869 = true := by
  dsimp only [t225869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228484_ok,t228485_ok]
  decide +kernel
def t225868 : CertTree := (.conflictDup 5 8 8 10)
theorem t225868_ok : checkTreeNode 11 72 16 [1,2,7,11,12,5,8,6,15,4] [] [] t225868 = true := by
  decide +kernel
def t225867 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t225867_ok : checkTreeNode 11 72 16 [1,2,7,11,12,5,8,6,0,4] [15] [] t225867 = true := by
  decide +kernel
def t220446 : CertTree := (.conflictDup 5 8 8 10)
theorem t220446_ok : checkTreeNode 11 72 15 [1,2,8,9,0,5,7,6,14,4] [] [] t220446 = true := by
  decide +kernel
def t220445 : CertTree := (.conflictDup 1 4 4 6)
theorem t220445_ok : checkTreeNode 11 72 15 [1,2,8,9,14,5,7,6,0,4] [] [] t220445 = true := by
  decide +kernel
def t220444 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t220444_ok : checkTreeNode 11 72 15 [1,2,8,9,0,5,7,6,0,4] [14] [] t220444 = true := by
  decide +kernel
def t220443 : CertTree := (.advance 6 8 t225869)
theorem t220443_ok : checkTreeNode 11 72 15 [1,2,8,0,7,5,9,6,13,4] [] [] t220443 = true := by
  dsimp only [t220443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225869_ok]
  decide +kernel
def t220442 : CertTree := (.branch false t225867 [(8,t225868)])
theorem t220442_ok : checkTreeNode 11 72 15 [1,2,7,11,12,5,8,6,0,4] [] [] t220442 = true := by
  dsimp only [t220442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225867_ok,t225868_ok]
  decide +kernel
def t220441 : CertTree := (.conflictDup 2 5 6 10)
theorem t220441_ok : checkTreeNode 11 72 15 [1,2,14,8,7,5,6,10,9,4] [] [] t220441 = true := by
  decide +kernel
def t220440 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220440_ok : checkTreeNode 11 72 15 [1,2,0,8,7,5,6,10,9,4] [14] [] t220440 = true := by
  decide +kernel
def t207947 : CertTree := (.branch false t220444 [(4,t220445),(8,t220446)])
theorem t207947_ok : checkTreeNode 11 72 14 [1,2,8,9,0,5,7,6,0,4] [] [] t207947 = true := by
  dsimp only [t207947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220444_ok,t220445_ok,t220446_ok]
  decide +kernel
def t207946 : CertTree := (.advance 5 7 t220443)
theorem t207946_ok : checkTreeNode 11 72 14 [1,2,8,0,7,5,9,6,13,4] [] [] t207946 = true := by
  dsimp only [t207946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220443_ok]
  decide +kernel
def t207945 : CertTree := (.conflictDup 3 5 5 8)
theorem t207945_ok : checkTreeNode 11 72 14 [1,2,8,13,7,5,9,6,0,4] [] [] t207945 = true := by
  decide +kernel
def t207944 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207944_ok : checkTreeNode 11 72 14 [1,2,8,0,7,5,9,6,0,4] [13] [] t207944 = true := by
  decide +kernel
def t207943 : CertTree := (.advance 6 8 t220442)
theorem t207943_ok : checkTreeNode 11 72 14 [1,2,7,11,12,5,8,6,0,4] [] [] t207943 = true := by
  dsimp only [t207943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220442_ok]
  decide +kernel
def t207942 : CertTree := (.branch false t220440 [(2,t220441)])
theorem t207942_ok : checkTreeNode 11 72 14 [1,2,0,8,7,5,6,10,9,4] [] [] t207942 = true := by
  dsimp only [t207942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220440_ok,t220441_ok]
  decide +kernel
def t184179 : CertTree := (.advance 6 8 t207947)
theorem t184179_ok : checkTreeNode 11 72 13 [1,2,8,9,0,5,7,6,0,4] [] [] t184179 = true := by
  dsimp only [t184179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207947_ok]
  decide +kernel
def t184178 : CertTree := (.branch false t207944 [(3,t207945),(8,t207946)])
theorem t184178_ok : checkTreeNode 11 72 13 [1,2,8,0,7,5,9,6,0,4] [] [] t184178 = true := by
  dsimp only [t184178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207944_ok,t207945_ok,t207946_ok]
  decide +kernel
def t184177 : CertTree := (.conflictDup 4 6 8 10)
theorem t184177_ok : checkTreeNode 11 72 13 [1,2,7,0,11,5,8,6,12,4] [] [] t184177 = true := by
  decide +kernel
def t184176 : CertTree := (.conflictDup 2 4 5 8)
theorem t184176_ok : checkTreeNode 11 72 13 [1,2,7,12,11,5,8,6,0,4] [] [] t184176 = true := by
  decide +kernel
def t184175 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184175_ok : checkTreeNode 11 72 13 [1,2,7,0,11,5,8,6,0,4] [12] [] t184175 = true := by
  decide +kernel
def t184174 : CertTree := (.conflictDup 2 4 7 9)
theorem t184174_ok : checkTreeNode 11 72 13 [1,2,7,11,0,5,8,6,12,4] [] [] t184174 = true := by
  decide +kernel
def t184173 : CertTree := (.advance 5 7 t207943)
theorem t184173_ok : checkTreeNode 11 72 13 [1,2,7,11,12,5,8,6,0,4] [] [] t184173 = true := by
  dsimp only [t184173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207943_ok]
  decide +kernel
def t184172 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t184172_ok : checkTreeNode 11 72 13 [1,2,7,11,0,5,8,6,0,4] [12] [] t184172 = true := by
  decide +kernel
def t184171 : CertTree := (.conflictDup 5 7 7 9)
theorem t184171_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,12,6,11,4] [] [] t184171 = true := by
  decide +kernel
def t184170 : CertTree := (.conflictDup 1 4 7 10)
theorem t184170_ok : checkTreeNode 11 72 13 [1,2,7,12,8,5,0,6,11,4] [] [] t184170 = true := by
  decide +kernel
def t184169 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t184169_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,0,6,11,4] [12] [] t184169 = true := by
  decide +kernel
def t184168 : CertTree := (.conflictDup 5 7 8 10)
theorem t184168_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,11,6,12,4] [] [] t184168 = true := by
  decide +kernel
def t184167 : CertTree := (.conflictDup 0 4 5 8)
theorem t184167_ok : checkTreeNode 11 72 13 [1,2,7,12,8,5,11,6,0,4] [] [] t184167 = true := by
  decide +kernel
def t184166 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t184166_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,11,6,0,4] [12] [] t184166 = true := by
  decide +kernel
def t184165 : CertTree := (.conflictDup 2 4 7 9)
theorem t184165_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,0,6,12,4] [] [] t184165 = true := by
  decide +kernel
def t184164 : CertTree := (.conflictDup 2 4 6 8)
theorem t184164_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,12,6,0,4] [] [] t184164 = true := by
  decide +kernel
def t184163 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184163_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,0,6,0,4] [12] [] t184163 = true := by
  decide +kernel
def t184162 : CertTree := (.conflictDup 4 6 8 10)
theorem t184162_ok : checkTreeNode 11 72 13 [1,2,7,8,11,5,0,6,12,4] [] [] t184162 = true := by
  decide +kernel
def t184161 : CertTree := (.conflictDup 0 4 6 8)
theorem t184161_ok : checkTreeNode 11 72 13 [1,2,7,8,11,5,12,6,0,4] [] [] t184161 = true := by
  decide +kernel
def t184160 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184160_ok : checkTreeNode 11 72 13 [1,2,7,8,11,5,0,6,0,4] [12] [] t184160 = true := by
  decide +kernel
def t184159 : CertTree := (.advance 8 10 t207942)
theorem t184159_ok : checkTreeNode 11 72 13 [1,2,0,8,7,5,6,10,9,4] [] [] t184159 = true := by
  dsimp only [t184159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207942_ok]
  decide +kernel
def t184158 : CertTree := (.conflictDup 2 4 7 10)
theorem t184158_ok : checkTreeNode 11 72 13 [1,2,12,8,6,5,10,7,9,4] [] [] t184158 = true := by
  decide +kernel
def t184157 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184157_ok : checkTreeNode 11 72 13 [1,2,0,8,6,5,10,7,9,4] [12] [] t184157 = true := by
  decide +kernel
def t152085 : CertTree := (.advance 5 7 t184179)
theorem t152085_ok : checkTreeNode 11 72 12 [1,2,8,9,0,5,7,6,0,4] [] [] t152085 = true := by
  dsimp only [t152085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184179_ok]
  decide +kernel
def t152084 : CertTree := (.advance 4 6 t184178)
theorem t152084_ok : checkTreeNode 11 72 12 [1,2,8,0,7,5,9,6,0,4] [] [] t152084 = true := by
  dsimp only [t152084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184178_ok]
  decide +kernel
def t152083 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t152083_ok : checkTreeNode 11 72 12 [1,2,7,0,0,5,8,6,11,4] [] [] t152083 = true := by
  decide +kernel
def t152082 : CertTree := (.branch false t184175 [(3,t184176),(8,t184177)])
theorem t152082_ok : checkTreeNode 11 72 12 [1,2,7,0,11,5,8,6,0,4] [] [] t152082 = true := by
  dsimp only [t152082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184175_ok,t184176_ok,t184177_ok]
  decide +kernel
def t152081 : CertTree := (.branch false t184172 [(4,t184173),(8,t184174)])
theorem t152081_ok : checkTreeNode 11 72 12 [1,2,7,11,0,5,8,6,0,4] [] [] t152081 = true := by
  dsimp only [t152081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184172_ok,t184173_ok,t184174_ok]
  decide +kernel
def t152080 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152080_ok : checkTreeNode 11 72 12 [1,2,7,0,0,5,8,6,0,4] [11] [] t152080 = true := by
  decide +kernel
def t152079 : CertTree := (.branch false t184169 [(3,t184170),(6,t184171)])
theorem t152079_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,0,6,11,4] [] [] t152079 = true := by
  dsimp only [t152079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184169_ok,t184170_ok,t184171_ok]
  decide +kernel
def t152078 : CertTree := (.branch false t184166 [(3,t184167),(8,t184168)])
theorem t152078_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,11,6,0,4] [] [] t152078 = true := by
  dsimp only [t152078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184166_ok,t184167_ok,t184168_ok]
  decide +kernel
def t152077 : CertTree := (.branch false t184163 [(6,t184164),(8,t184165)])
theorem t152077_ok : checkTreeNode 11 72 12 [1,2,7,11,8,5,0,6,0,4] [] [] t152077 = true := by
  dsimp only [t152077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184163_ok,t184164_ok,t184165_ok]
  decide +kernel
def t152076 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152076_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,0,6,0,4] [11] [] t152076 = true := by
  decide +kernel
def t152075 : CertTree := (.conflictDup 2 4 8 10)
theorem t152075_ok : checkTreeNode 11 72 12 [1,2,7,8,0,5,0,6,11,4] [] [] t152075 = true := by
  decide +kernel
def t152074 : CertTree := (.conflictDup 1 4 6 8)
theorem t152074_ok : checkTreeNode 11 72 12 [1,2,7,8,0,5,11,6,0,4] [] [] t152074 = true := by
  decide +kernel
def t152073 : CertTree := (.branch false t184160 [(6,t184161),(8,t184162)])
theorem t152073_ok : checkTreeNode 11 72 12 [1,2,7,8,11,5,0,6,0,4] [] [] t152073 = true := by
  dsimp only [t152073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184160_ok,t184161_ok,t184162_ok]
  decide +kernel
def t152072 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t152072_ok : checkTreeNode 11 72 12 [1,2,7,8,0,5,0,6,0,4] [11] [] t152072 = true := by
  decide +kernel
def t152071 : CertTree := (.advance 4 6 t184159)
theorem t152071_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,6,10,9,4] [] [] t152071 = true := by
  dsimp only [t152071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184159_ok]
  decide +kernel
def t152070 : CertTree := (.branch false t184157 [(2,t184158)])
theorem t152070_ok : checkTreeNode 11 72 12 [1,2,0,8,6,5,10,7,9,4] [] [] t152070 = true := by
  dsimp only [t152070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184157_ok,t184158_ok]
  decide +kernel
def t113973 : CertTree := (.conflictDup 4 6 6 8)
theorem t113973_ok : checkTreeNode 11 72 11 [1,2,0,8,10,5,9,6,7,4] [] [] t113973 = true := by
  decide +kernel
def t113972 : CertTree := (.conflictDup 0 3 7 9)
theorem t113972_ok : checkTreeNode 11 72 11 [1,2,10,8,0,5,9,6,7,4] [] [] t113972 = true := by
  decide +kernel
def t113971 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113971_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,9,6,7,4] [10] [] t113971 = true := by
  decide +kernel
def t113970 : CertTree := (.conflictDup 4 6 8 10)
theorem t113970_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,6,10,4] [] [] t113970 = true := by
  decide +kernel
def t113969 : CertTree := (.conflictDup 0 3 6 8)
theorem t113969_ok : checkTreeNode 11 72 11 [1,2,10,8,9,5,7,6,0,4] [] [] t113969 = true := by
  decide +kernel
def t113968 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113968_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,6,0,4] [10] [] t113968 = true := by
  decide +kernel
def t113967 : CertTree := (.advance 0 3 t152085)
theorem t113967_ok : checkTreeNode 11 72 11 [1,2,8,9,0,5,7,6,0,4] [] [] t113967 = true := by
  dsimp only [t113967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152085_ok]
  decide +kernel
def t113966 : CertTree := (.conflictDup 6 8 8 10)
theorem t113966_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,8,6,10,4] [] [] t113966 = true := by
  decide +kernel
def t113965 : CertTree := (.conflictDup 2 4 5 8)
theorem t113965_ok : checkTreeNode 11 72 11 [1,2,10,9,7,5,8,6,0,4] [] [] t113965 = true := by
  decide +kernel
def t113964 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113964_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,8,6,0,4] [10] [] t113964 = true := by
  decide +kernel
def t113963 : CertTree := (.advance 0 3 t152084)
theorem t113963_ok : checkTreeNode 11 72 11 [1,2,8,0,7,5,9,6,0,4] [] [] t113963 = true := by
  dsimp only [t113963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152084_ok]
  decide +kernel
def t113962 : CertTree := (.branch false t152080 [(3,t152081),(4,t152082),(8,t152083)])
theorem t113962_ok : checkTreeNode 11 72 11 [1,2,7,0,0,5,8,6,0,4] [] [] t113962 = true := by
  dsimp only [t113962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152080_ok,t152081_ok,t152082_ok,t152083_ok]
  decide +kernel
def t113961 : CertTree := (.branch false t152076 [(3,t152077),(6,t152078),(8,t152079)])
theorem t113961_ok : checkTreeNode 11 72 11 [1,2,7,0,8,5,0,6,0,4] [] [] t113961 = true := by
  dsimp only [t113961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152076_ok,t152077_ok,t152078_ok,t152079_ok]
  decide +kernel
def t113960 : CertTree := (.branch false t152072 [(4,t152073),(6,t152074),(8,t152075)])
theorem t113960_ok : checkTreeNode 11 72 11 [1,2,7,8,0,5,0,6,0,4] [] [] t113960 = true := by
  dsimp only [t113960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152072_ok,t152073_ok,t152074_ok,t152075_ok]
  decide +kernel
def t113959 : CertTree := (.conflictDup 3 5 7 10)
theorem t113959_ok : checkTreeNode 11 72 11 [1,2,0,10,9,5,6,7,8,4] [] [] t113959 = true := by
  decide +kernel
def t113958 : CertTree := (.conflictDup 1 3 8 10)
theorem t113958_ok : checkTreeNode 11 72 11 [1,2,10,0,9,5,6,7,8,4] [] [] t113958 = true := by
  decide +kernel
def t113957 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113957_ok : checkTreeNode 11 72 11 [1,2,0,0,9,5,6,7,8,4] [10] [] t113957 = true := by
  decide +kernel
def t113956 : CertTree := (.conflictDup 3 5 7 10)
theorem t113956_ok : checkTreeNode 11 72 11 [1,2,0,9,10,5,6,7,8,4] [] [] t113956 = true := by
  decide +kernel
def t113955 : CertTree := (.conflictDup 1 3 8 10)
theorem t113955_ok : checkTreeNode 11 72 11 [1,2,10,9,0,5,6,7,8,4] [] [] t113955 = true := by
  decide +kernel
def t113954 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113954_ok : checkTreeNode 11 72 11 [1,2,0,9,0,5,6,7,8,4] [10] [] t113954 = true := by
  decide +kernel
def t113953 : CertTree := (.conflictDup 4 6 8 10)
theorem t113953_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,6,7,10,4] [] [] t113953 = true := by
  decide +kernel
def t113952 : CertTree := (.conflictDup 0 3 6 8)
theorem t113952_ok : checkTreeNode 11 72 11 [1,2,10,8,9,5,6,7,0,4] [] [] t113952 = true := by
  decide +kernel
def t113951 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113951_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,6,7,0,4] [10] [] t113951 = true := by
  decide +kernel
def t113950 : CertTree := (.conflictDup 3 5 7 9)
theorem t113950_ok : checkTreeNode 11 72 11 [1,2,0,10,7,5,6,8,9,4] [] [] t113950 = true := by
  decide +kernel
def t113949 : CertTree := (.conflictDup 0 3 8 10)
theorem t113949_ok : checkTreeNode 11 72 11 [1,2,10,0,7,5,6,8,9,4] [] [] t113949 = true := by
  decide +kernel
def t113948 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113948_ok : checkTreeNode 11 72 11 [1,2,0,0,7,5,6,8,9,4] [10] [] t113948 = true := by
  decide +kernel
def t113947 : CertTree := (.conflictDup 6 8 8 10)
theorem t113947_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,6,8,10,4] [] [] t113947 = true := by
  decide +kernel
def t113946 : CertTree := (.conflictDup 2 4 5 8)
theorem t113946_ok : checkTreeNode 11 72 11 [1,2,10,9,7,5,6,8,0,4] [] [] t113946 = true := by
  decide +kernel
def t113945 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113945_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,6,8,0,4] [10] [] t113945 = true := by
  decide +kernel
def t113944 : CertTree := (.advance 5 7 t152071)
theorem t113944_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,6,10,9,4] [] [] t113944 = true := by
  dsimp only [t113944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152071_ok]
  decide +kernel
def t113943 : CertTree := (.conflictDup 0 3 8 10)
theorem t113943_ok : checkTreeNode 11 72 11 [1,2,10,8,7,5,6,0,9,4] [] [] t113943 = true := by
  decide +kernel
def t113942 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113942_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,6,0,9,4] [10] [] t113942 = true := by
  decide +kernel
def t113941 : CertTree := (.conflictDup 4 7 7 10)
theorem t113941_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,6,9,8,4] [] [] t113941 = true := by
  decide +kernel
def t113940 : CertTree := (.conflictDup 1 3 8 10)
theorem t113940_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,6,9,8,4] [] [] t113940 = true := by
  decide +kernel
def t113939 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113939_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,6,9,8,4] [10] [] t113939 = true := by
  decide +kernel
def t113938 : CertTree := (.conflictDup 3 5 6 8)
theorem t113938_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,6,10,8,4] [] [] t113938 = true := by
  decide +kernel
def t113937 : CertTree := (.conflictDup 1 3 8 10)
theorem t113937_ok : checkTreeNode 11 72 11 [1,2,10,7,9,5,6,0,8,4] [] [] t113937 = true := by
  decide +kernel
def t113936 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113936_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,6,0,8,4] [10] [] t113936 = true := by
  decide +kernel
def t113935 : CertTree := (.conflictDup 4 7 7 10)
theorem t113935_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,6,8,9,4] [] [] t113935 = true := by
  decide +kernel
def t113934 : CertTree := (.conflictDup 0 3 8 10)
theorem t113934_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,6,8,9,4] [] [] t113934 = true := by
  decide +kernel
def t113933 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113933_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,6,8,9,4] [10] [] t113933 = true := by
  decide +kernel
def t113932 : CertTree := (.conflictDup 3 5 6 8)
theorem t113932_ok : checkTreeNode 11 72 11 [1,2,0,10,6,5,9,7,8,4] [] [] t113932 = true := by
  decide +kernel
def t113931 : CertTree := (.conflictDup 1 3 8 10)
theorem t113931_ok : checkTreeNode 11 72 11 [1,2,10,0,6,5,9,7,8,4] [] [] t113931 = true := by
  decide +kernel
def t113930 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113930_ok : checkTreeNode 11 72 11 [1,2,0,0,6,5,9,7,8,4] [10] [] t113930 = true := by
  decide +kernel
def t113929 : CertTree := (.advance 4 6 t152070)
theorem t113929_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,10,7,9,4] [] [] t113929 = true := by
  dsimp only [t113929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152070_ok]
  decide +kernel
def t113928 : CertTree := (.conflictDup 0 3 8 10)
theorem t113928_ok : checkTreeNode 11 72 11 [1,2,10,8,6,5,0,7,9,4] [] [] t113928 = true := by
  decide +kernel
def t113927 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t113927_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,0,7,9,4] [10] [] t113927 = true := by
  decide +kernel
def t113926 : CertTree := (.conflictDup 3 6 7 10)
theorem t113926_ok : checkTreeNode 11 72 11 [1,2,0,10,6,5,7,8,9,4] [] [] t113926 = true := by
  decide +kernel
def t113925 : CertTree := (.conflictDup 0 3 8 10)
theorem t113925_ok : checkTreeNode 11 72 11 [1,2,10,0,6,5,7,8,9,4] [] [] t113925 = true := by
  decide +kernel
def t113924 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113924_ok : checkTreeNode 11 72 11 [1,2,0,0,6,5,7,8,9,4] [10] [] t113924 = true := by
  decide +kernel
def t113923 : CertTree := (.conflictDup 3 6 7 9)
theorem t113923_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,10,9,4] [] [] t113923 = true := by
  decide +kernel
def t113922 : CertTree := (.conflictDup 0 3 8 10)
theorem t113922_ok : checkTreeNode 11 72 11 [1,2,10,8,6,5,7,0,9,4] [] [] t113922 = true := by
  decide +kernel
def t113921 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113921_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,0,9,4] [10] [] t113921 = true := by
  decide +kernel
def t113920 : CertTree := (.conflictDup 3 5 8 10)
theorem t113920_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,9,10,4] [] [] t113920 = true := by
  decide +kernel
def t113919 : CertTree := (.conflictDup 0 4 5 8)
theorem t113919_ok : checkTreeNode 11 72 11 [1,2,10,8,6,5,7,9,0,4] [] [] t113919 = true := by
  decide +kernel
def t113918 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113918_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,9,0,4] [10] [] t113918 = true := by
  decide +kernel
def t113917 : CertTree := (.conflictDup 4 7 7 10)
theorem t113917_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,10,9,8,4] [] [] t113917 = true := by
  decide +kernel
def t113916 : CertTree := (.conflictDup 1 3 8 10)
theorem t113916_ok : checkTreeNode 11 72 11 [1,2,10,7,6,5,0,9,8,4] [] [] t113916 = true := by
  decide +kernel
def t113915 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t113915_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,0,9,8,4] [10] [] t113915 = true := by
  decide +kernel
def t113914 : CertTree := (.conflictDup 3 6 7 9)
theorem t113914_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,10,8,4] [] [] t113914 = true := by
  decide +kernel
def t113913 : CertTree := (.conflictDup 1 3 8 10)
theorem t113913_ok : checkTreeNode 11 72 11 [1,2,10,7,6,5,9,0,8,4] [] [] t113913 = true := by
  decide +kernel
def t113912 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113912_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,0,8,4] [10] [] t113912 = true := by
  decide +kernel
def t113911 : CertTree := (.conflictDup 5 7 8 10)
theorem t113911_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,8,10,4] [] [] t113911 = true := by
  decide +kernel
def t113910 : CertTree := (.conflictDup 2 4 6 8)
theorem t113910_ok : checkTreeNode 11 72 11 [1,2,10,7,6,5,9,8,0,4] [] [] t113910 = true := by
  decide +kernel
def t113909 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113909_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,8,0,4] [10] [] t113909 = true := by
  decide +kernel
def t75106 : CertTree := (.branch false t113971 [(2,t113972),(4,t113973)])
theorem t75106_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,6,7,4] [] [] t75106 = true := by
  dsimp only [t75106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113971_ok,t113972_ok,t113973_ok]
  decide +kernel
def t75105 : CertTree := (.conflictDup 3 5 7 10)
theorem t75105_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,6,7,4] [] [] t75105 = true := by
  decide +kernel
def t75104 : CertTree := (.conflictDup 1 3 8 10)
theorem t75104_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,6,7,4] [] [] t75104 = true := by
  decide +kernel
def t75103 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75103_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,6,7,4] [9] [] t75103 = true := by
  decide +kernel
def t75102 : CertTree := (.conflictDup 6 8 8 10)
theorem t75102_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,6,9,4] [] [] t75102 = true := by
  decide +kernel
def t75101 : CertTree := (.branch false t113968 [(2,t113969),(8,t113970)])
theorem t75101_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,7,6,0,4] [] [] t75101 = true := by
  dsimp only [t75101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113968_ok,t113969_ok,t113970_ok]
  decide +kernel
def t75100 : CertTree := (.conflictDup 0 3 5 7)
theorem t75100_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,7,6,0,4] [] [] t75100 = true := by
  decide +kernel
def t75099 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75099_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,6,0,4] [9] [] t75099 = true := by
  decide +kernel
def t75098 : CertTree := (.conflictDup 6 8 8 10)
theorem t75098_ok : checkTreeNode 11 72 10 [1,2,8,0,0,5,7,6,9,4] [] [] t75098 = true := by
  decide +kernel
def t75097 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t75097_ok : checkTreeNode 11 72 10 [1,2,8,0,9,5,7,6,0,4] [] [] t75097 = true := by
  decide +kernel
def t75096 : CertTree := (.advance 1 3 t113967)
theorem t75096_ok : checkTreeNode 11 72 10 [1,2,8,9,0,5,7,6,0,4] [] [] t75096 = true := by
  dsimp only [t75096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113967_ok]
  decide +kernel
def t75095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t75095_ok : checkTreeNode 11 72 10 [1,2,8,0,0,5,7,6,0,4] [9] [] t75095 = true := by
  decide +kernel
def t75094 : CertTree := (.conflictDup 5 7 8 10)
theorem t75094_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,6,9,4] [] [] t75094 = true := by
  decide +kernel
def t75093 : CertTree := (.branch false t113964 [(2,t113965),(8,t113966)])
theorem t75093_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,8,6,0,4] [] [] t75093 = true := by
  dsimp only [t75093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113964_ok,t113965_ok,t113966_ok]
  decide +kernel
def t75092 : CertTree := (.conflictDup 0 3 4 6)
theorem t75092_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,8,6,0,4] [] [] t75092 = true := by
  decide +kernel
def t75091 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75091_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,6,0,4] [9] [] t75091 = true := by
  decide +kernel
def t75090 : CertTree := (.conflictDup 3 5 7 9)
theorem t75090_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,6,9,4] [] [] t75090 = true := by
  decide +kernel
def t75089 : CertTree := (.conflictDup 3 5 6 8)
theorem t75089_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,6,0,4] [] [] t75089 = true := by
  decide +kernel
def t75088 : CertTree := (.conflictDup 0 3 4 6)
theorem t75088_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,6,0,4] [] [] t75088 = true := by
  decide +kernel
def t75087 : CertTree := (.dual 10000 [(769,p 0x54a4a0a94730839439c834518828c2),(385,p 0x1529282241cc24418820c2)] [])
theorem t75087_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,6,0,4] [9] [] t75087 = true := by
  decide +kernel
def t75086 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t75086_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,0,6,9,4] [] [] t75086 = true := by
  decide +kernel
def t75085 : CertTree := (.advance 1 3 t113963)
theorem t75085_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,9,6,0,4] [] [] t75085 = true := by
  dsimp only [t75085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113963_ok]
  decide +kernel
def t75084 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca),(1,p 0x4a52)] [])
theorem t75084_ok : checkTreeNode 11 72 10 [1,2,8,9,7,5,0,6,0,4] [] [] t75084 = true := by
  decide +kernel
def t75083 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t75083_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,0,6,0,4] [9] [] t75083 = true := by
  decide +kernel
def t75082 : CertTree := (.conflictDup 5 7 7 9)
theorem t75082_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,6,8,4] [] [] t75082 = true := by
  decide +kernel
def t75081 : CertTree := (.conflictDup 4 6 7 9)
theorem t75081_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,6,8,4] [] [] t75081 = true := by
  decide +kernel
def t75080 : CertTree := (.conflictDup 0 3 8 10)
theorem t75080_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,6,8,4] [] [] t75080 = true := by
  decide +kernel
def t75079 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75079_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,6,8,4] [9] [] t75079 = true := by
  decide +kernel
def t75078 : CertTree := (.conflictDup 5 7 8 10)
theorem t75078_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,6,9,4] [] [] t75078 = true := by
  decide +kernel
def t75077 : CertTree := (.conflictDup 4 6 6 8)
theorem t75077_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,8,6,0,4] [] [] t75077 = true := by
  decide +kernel
def t75076 : CertTree := (.conflictDup 0 4 5 8)
theorem t75076_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,8,6,0,4] [] [] t75076 = true := by
  decide +kernel
def t75075 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75075_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,6,0,4] [9] [] t75075 = true := by
  decide +kernel
def t75074 : CertTree := (.conflictDup 4 6 8 10)
theorem t75074_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,6,9,4] [] [] t75074 = true := by
  decide +kernel
def t75073 : CertTree := (.conflictDup 3 5 6 8)
theorem t75073_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,6,0,4] [] [] t75073 = true := by
  decide +kernel
def t75072 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t75072_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,6,0,4] [] [] t75072 = true := by
  decide +kernel
def t75071 : CertTree := (.dual 10000 [(769,p 0x54a4a0a94730839439c834518828c2),(385,p 0x1529282241cc24418820c2)] [])
theorem t75071_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,6,0,4] [9] [] t75071 = true := by
  decide +kernel
def t75070 : CertTree := (.conflictDup 2 4 7 9)
theorem t75070_ok : checkTreeNode 11 72 10 [1,2,8,7,0,5,0,6,9,4] [] [] t75070 = true := by
  decide +kernel
def t75069 : CertTree := (.conflictDup 2 4 6 8)
theorem t75069_ok : checkTreeNode 11 72 10 [1,2,8,7,0,5,9,6,0,4] [] [] t75069 = true := by
  decide +kernel
def t75068 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t75068_ok : checkTreeNode 11 72 10 [1,2,8,7,9,5,0,6,0,4] [] [] t75068 = true := by
  decide +kernel
def t75067 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t75067_ok : checkTreeNode 11 72 10 [1,2,8,7,0,5,0,6,0,4] [9] [] t75067 = true := by
  decide +kernel
def t75066 : CertTree := (.advance 0 3 t113962)
theorem t75066_ok : checkTreeNode 11 72 10 [1,2,7,0,0,5,8,6,0,4] [] [] t75066 = true := by
  dsimp only [t75066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113962_ok]
  decide +kernel
def t75065 : CertTree := (.advance 0 3 t113961)
theorem t75065_ok : checkTreeNode 11 72 10 [1,2,7,0,8,5,0,6,0,4] [] [] t75065 = true := by
  dsimp only [t75065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113961_ok]
  decide +kernel
def t75064 : CertTree := (.advance 0 3 t113960)
theorem t75064_ok : checkTreeNode 11 72 10 [1,2,7,8,0,5,0,6,0,4] [] [] t75064 = true := by
  dsimp only [t75064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113960_ok]
  decide +kernel
def t75063 : CertTree := (.branch false t113957 [(2,t113958),(3,t113959)])
theorem t75063_ok : checkTreeNode 11 72 10 [1,2,0,0,9,5,6,7,8,4] [] [] t75063 = true := by
  dsimp only [t75063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113957_ok,t113958_ok,t113959_ok]
  decide +kernel
def t75062 : CertTree := (.branch false t113954 [(2,t113955),(4,t113956)])
theorem t75062_ok : checkTreeNode 11 72 10 [1,2,0,9,0,5,6,7,8,4] [] [] t75062 = true := by
  dsimp only [t75062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113954_ok,t113955_ok,t113956_ok]
  decide +kernel
def t75061 : CertTree := (.conflictDup 0 3 8 10)
theorem t75061_ok : checkTreeNode 11 72 10 [1,2,9,0,0,5,6,7,8,4] [] [] t75061 = true := by
  decide +kernel
def t75060 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t75060_ok : checkTreeNode 11 72 10 [1,2,0,0,0,5,6,7,8,4] [9] [] t75060 = true := by
  decide +kernel
def t75059 : CertTree := (.conflictDup 6 8 8 10)
theorem t75059_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,6,7,9,4] [] [] t75059 = true := by
  decide +kernel
def t75058 : CertTree := (.branch false t113951 [(2,t113952),(8,t113953)])
theorem t75058_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,6,7,0,4] [] [] t75058 = true := by
  dsimp only [t75058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113951_ok,t113952_ok,t113953_ok]
  decide +kernel
def t75057 : CertTree := (.conflictDup 1 3 5 7)
theorem t75057_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,6,7,0,4] [] [] t75057 = true := by
  decide +kernel
def t75056 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75056_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,6,7,0,4] [9] [] t75056 = true := by
  decide +kernel
def t75055 : CertTree := (.branch false t113948 [(2,t113949),(3,t113950)])
theorem t75055_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,6,8,9,4] [] [] t75055 = true := by
  dsimp only [t75055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113948_ok,t113949_ok,t113950_ok]
  decide +kernel
def t75054 : CertTree := (.branch false t113945 [(2,t113946),(8,t113947)])
theorem t75054_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,6,8,0,4] [] [] t75054 = true := by
  dsimp only [t75054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113945_ok,t113946_ok,t113947_ok]
  decide +kernel
def t75053 : CertTree := (.conflictDup 1 3 5 7)
theorem t75053_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,6,8,0,4] [] [] t75053 = true := by
  decide +kernel
def t75052 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75052_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,6,8,0,4] [9] [] t75052 = true := by
  decide +kernel
def t75051 : CertTree := (.branch false t113942 [(2,t113943),(7,t113944)])
theorem t75051_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,0,9,4] [] [] t75051 = true := by
  dsimp only [t75051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113942_ok,t113943_ok,t113944_ok]
  decide +kernel
def t75050 : CertTree := (.conflictDup 3 5 6 8)
theorem t75050_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,9,0,4] [] [] t75050 = true := by
  decide +kernel
def t75049 : CertTree := (.conflictDup 1 3 5 7)
theorem t75049_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,6,0,0,4] [] [] t75049 = true := by
  decide +kernel
def t75048 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t75048_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,0,0,4] [9] [] t75048 = true := by
  decide +kernel
def t75047 : CertTree := (.branch false t113939 [(2,t113940),(4,t113941)])
theorem t75047_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,9,8,4] [] [] t75047 = true := by
  dsimp only [t75047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113939_ok,t113940_ok,t113941_ok]
  decide +kernel
def t75046 : CertTree := (.branch false t113936 [(2,t113937),(7,t113938)])
theorem t75046_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,6,0,8,4] [] [] t75046 = true := by
  dsimp only [t75046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113936_ok,t113937_ok,t113938_ok]
  decide +kernel
def t75045 : CertTree := (.conflictDup 0 3 8 10)
theorem t75045_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,6,0,8,4] [] [] t75045 = true := by
  decide +kernel
def t75044 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75044_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,0,8,4] [9] [] t75044 = true := by
  decide +kernel
def t75043 : CertTree := (.branch false t113933 [(2,t113934),(4,t113935)])
theorem t75043_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,8,9,4] [] [] t75043 = true := by
  dsimp only [t75043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113933_ok,t113934_ok,t113935_ok]
  decide +kernel
def t75042 : CertTree := (.conflictDup 4 6 6 8)
theorem t75042_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,6,8,0,4] [] [] t75042 = true := by
  decide +kernel
def t75041 : CertTree := (.conflictDup 0 4 5 8)
theorem t75041_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,6,8,0,4] [] [] t75041 = true := by
  decide +kernel
def t75040 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75040_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,8,0,4] [9] [] t75040 = true := by
  decide +kernel
def t75039 : CertTree := (.conflictDup 4 6 8 10)
theorem t75039_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,0,9,4] [] [] t75039 = true := by
  decide +kernel
def t75038 : CertTree := (.conflictDup 3 5 6 8)
theorem t75038_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,9,0,4] [] [] t75038 = true := by
  decide +kernel
def t75037 : CertTree := (.conflictDup 1 3 5 7)
theorem t75037_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,6,0,0,4] [] [] t75037 = true := by
  decide +kernel
def t75036 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t75036_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,0,0,4] [9] [] t75036 = true := by
  decide +kernel
def t75035 : CertTree := (.branch false t113930 [(2,t113931),(3,t113932)])
theorem t75035_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,9,7,8,4] [] [] t75035 = true := by
  dsimp only [t75035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113930_ok,t113931_ok,t113932_ok]
  decide +kernel
def t75034 : CertTree := (.conflictDup 3 5 7 9)
theorem t75034_ok : checkTreeNode 11 72 10 [1,2,0,9,6,5,0,7,8,4] [] [] t75034 = true := by
  decide +kernel
def t75033 : CertTree := (.conflictDup 0 3 8 10)
theorem t75033_ok : checkTreeNode 11 72 10 [1,2,9,0,6,5,0,7,8,4] [] [] t75033 = true := by
  decide +kernel
def t75032 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t75032_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,0,7,8,4] [9] [] t75032 = true := by
  decide +kernel
def t75031 : CertTree := (.conflictDup 5 7 8 10)
theorem t75031_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,8,7,9,4] [] [] t75031 = true := by
  decide +kernel
def t75030 : CertTree := (.conflictDup 3 5 6 8)
theorem t75030_ok : checkTreeNode 11 72 10 [1,2,0,9,6,5,8,7,0,4] [] [] t75030 = true := by
  decide +kernel
def t75029 : CertTree := (.conflictDup 1 3 4 6)
theorem t75029_ok : checkTreeNode 11 72 10 [1,2,9,0,6,5,8,7,0,4] [] [] t75029 = true := by
  decide +kernel
def t75028 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75028_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,8,7,0,4] [9] [] t75028 = true := by
  decide +kernel
def t75027 : CertTree := (.branch false t113927 [(2,t113928),(6,t113929)])
theorem t75027_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,0,7,9,4] [] [] t75027 = true := by
  dsimp only [t75027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113927_ok,t113928_ok,t113929_ok]
  decide +kernel
def t75026 : CertTree := (.conflictDup 3 5 5 7)
theorem t75026_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,9,7,0,4] [] [] t75026 = true := by
  decide +kernel
def t75025 : CertTree := (.conflictDup 1 3 4 6)
theorem t75025_ok : checkTreeNode 11 72 10 [1,2,9,8,6,5,0,7,0,4] [] [] t75025 = true := by
  decide +kernel
def t75024 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t75024_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,0,7,0,4] [9] [] t75024 = true := by
  decide +kernel
def t75023 : CertTree := (.branch false t113924 [(2,t113925),(3,t113926)])
theorem t75023_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,7,8,9,4] [] [] t75023 = true := by
  dsimp only [t75023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113924_ok,t113925_ok,t113926_ok]
  decide +kernel
def t75022 : CertTree := (.conflictDup 3 5 6 8)
theorem t75022_ok : checkTreeNode 11 72 10 [1,2,0,9,6,5,7,8,0,4] [] [] t75022 = true := by
  decide +kernel
def t75021 : CertTree := (.conflictDup 0 3 5 7)
theorem t75021_ok : checkTreeNode 11 72 10 [1,2,9,0,6,5,7,8,0,4] [] [] t75021 = true := by
  decide +kernel
def t75020 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75020_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,7,8,0,4] [9] [] t75020 = true := by
  decide +kernel
def t75019 : CertTree := (.branch false t113921 [(2,t113922),(7,t113923)])
theorem t75019_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,0,9,4] [] [] t75019 = true := by
  dsimp only [t75019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113921_ok,t113922_ok,t113923_ok]
  decide +kernel
def t75018 : CertTree := (.branch false t113918 [(2,t113919),(8,t113920)])
theorem t75018_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,9,0,4] [] [] t75018 = true := by
  dsimp only [t75018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113918_ok,t113919_ok,t113920_ok]
  decide +kernel
def t75017 : CertTree := (.conflictDup 0 3 5 7)
theorem t75017_ok : checkTreeNode 11 72 10 [1,2,9,8,6,5,7,0,0,4] [] [] t75017 = true := by
  decide +kernel
def t75016 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t75016_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,0,0,4] [9] [] t75016 = true := by
  decide +kernel
def t75015 : CertTree := (.branch false t113915 [(2,t113916),(6,t113917)])
theorem t75015_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,9,8,4] [] [] t75015 = true := by
  dsimp only [t75015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113915_ok,t113916_ok,t113917_ok]
  decide +kernel
def t75014 : CertTree := (.branch false t113912 [(2,t113913),(7,t113914)])
theorem t75014_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,9,0,8,4] [] [] t75014 = true := by
  dsimp only [t75014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113912_ok,t113913_ok,t113914_ok]
  decide +kernel
def t75013 : CertTree := (.conflictDup 0 3 8 10)
theorem t75013_ok : checkTreeNode 11 72 10 [1,2,9,7,6,5,0,0,8,4] [] [] t75013 = true := by
  decide +kernel
def t75012 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t75012_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,0,8,4] [9] [] t75012 = true := by
  decide +kernel
def t75011 : CertTree := (.conflictDup 3 5 8 10)
theorem t75011_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,8,9,4] [] [] t75011 = true := by
  decide +kernel
def t75010 : CertTree := (.branch false t113909 [(2,t113910),(8,t113911)])
theorem t75010_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,9,8,0,4] [] [] t75010 = true := by
  dsimp only [t75010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113909_ok,t113910_ok,t113911_ok]
  decide +kernel
def t75009 : CertTree := (.conflictDup 1 3 4 6)
theorem t75009_ok : checkTreeNode 11 72 10 [1,2,9,7,6,5,0,8,0,4] [] [] t75009 = true := by
  decide +kernel
def t75008 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t75008_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,8,0,4] [9] [] t75008 = true := by
  decide +kernel
def t42276 : CertTree := (.conflictDup 5 7 7 9)
theorem t42276_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,6,7,4] [] [] t42276 = true := by
  decide +kernel
def t42275 : CertTree := (.conflictDup 4 6 7 9)
theorem t42275_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,6,7,4] [] [] t42275 = true := by
  decide +kernel
def t42274 : CertTree := (.branch false t75103 [(2,t75104),(4,t75105),(6,t75106)])
theorem t42274_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,6,7,4] [] [] t42274 = true := by
  dsimp only [t42274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75103_ok,t75104_ok,t75105_ok,t75106_ok]
  decide +kernel
def t42273 : CertTree := (.conflictDup 0 3 8 10)
theorem t42273_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,6,7,4] [] [] t42273 = true := by
  decide +kernel
def t42272 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42272_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,6,7,4] [8] [] t42272 = true := by
  decide +kernel
def t42271 : CertTree := (.conflictDup 5 7 8 10)
theorem t42271_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,6,8,4] [] [] t42271 = true := by
  decide +kernel
def t42270 : CertTree := (.conflictDup 4 6 6 8)
theorem t42270_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,7,6,0,4] [] [] t42270 = true := by
  decide +kernel
def t42269 : CertTree := (.branch false t75099 [(2,t75100),(4,t75101),(8,t75102)])
theorem t42269_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,7,6,0,4] [] [] t42269 = true := by
  dsimp only [t42269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75099_ok,t75100_ok,t75101_ok,t75102_ok]
  decide +kernel
def t42268 : CertTree := (.branch false t75095 [(3,t75096),(4,t75097),(8,t75098)])
theorem t42268_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,7,6,0,4] [] [] t42268 = true := by
  dsimp only [t42268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75095_ok,t75096_ok,t75097_ok,t75098_ok]
  decide +kernel
def t42267 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42267_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,6,0,4] [8] [] t42267 = true := by
  decide +kernel
def t42266 : CertTree := (.conflictDup 4 6 8 10)
theorem t42266_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,6,8,4] [] [] t42266 = true := by
  decide +kernel
def t42265 : CertTree := (.branch false t75091 [(2,t75092),(3,t75093),(8,t75094)])
theorem t42265_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,6,0,4] [] [] t42265 = true := by
  dsimp only [t42265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75091_ok,t75092_ok,t75093_ok,t75094_ok]
  decide +kernel
def t42264 : CertTree := (.branch false t75087 [(2,t75088),(6,t75089),(8,t75090)])
theorem t42264_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,6,0,4] [] [] t42264 = true := by
  dsimp only [t42264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75087_ok,t75088_ok,t75089_ok,t75090_ok]
  decide +kernel
def t42263 : CertTree := (.branch false t75083 [(3,t75084),(6,t75085),(8,t75086)])
theorem t42263_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,6,0,4] [] [] t42263 = true := by
  dsimp only [t42263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75083_ok,t75084_ok,t75085_ok,t75086_ok]
  decide +kernel
def t42262 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42262_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,6,0,4] [8] [] t42262 = true := by
  decide +kernel
def t42261 : CertTree := (.branch false t75079 [(2,t75080),(4,t75081),(6,t75082)])
theorem t42261_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,6,8,4] [] [] t42261 = true := by
  dsimp only [t42261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75079_ok,t75080_ok,t75081_ok,t75082_ok]
  decide +kernel
def t42260 : CertTree := (.branch false t75075 [(2,t75076),(4,t75077),(8,t75078)])
theorem t42260_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,6,0,4] [] [] t42260 = true := by
  dsimp only [t42260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75075_ok,t75076_ok,t75077_ok,t75078_ok]
  decide +kernel
def t42259 : CertTree := (.branch false t75071 [(2,t75072),(6,t75073),(8,t75074)])
theorem t42259_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,6,0,4] [] [] t42259 = true := by
  dsimp only [t42259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75071_ok,t75072_ok,t75073_ok,t75074_ok]
  decide +kernel
def t42258 : CertTree := (.branch false t75067 [(4,t75068),(6,t75069),(8,t75070)])
theorem t42258_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,6,0,4] [] [] t42258 = true := by
  dsimp only [t42258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75067_ok,t75068_ok,t75069_ok,t75070_ok]
  decide +kernel
def t42257 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t42257_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,6,0,4] [8] [] t42257 = true := by
  decide +kernel
def t42256 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t42256_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,0,6,8,4] [] [] t42256 = true := by
  decide +kernel
def t42255 : CertTree := (.advance 1 3 t75066)
theorem t42255_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,8,6,0,4] [] [] t42255 = true := by
  dsimp only [t42255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75066_ok]
  decide +kernel
def t42254 : CertTree := (.advance 1 3 t75065)
theorem t42254_ok : checkTreeNode 11 72 9 [1,2,7,0,8,5,0,6,0,4] [] [] t42254 = true := by
  dsimp only [t42254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75065_ok]
  decide +kernel
def t42253 : CertTree := (.advance 1 3 t75064)
theorem t42253_ok : checkTreeNode 11 72 9 [1,2,7,8,0,5,0,6,0,4] [] [] t42253 = true := by
  dsimp only [t42253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75064_ok]
  decide +kernel
def t42252 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t42252_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,0,6,0,4] [8] [] t42252 = true := by
  decide +kernel
def t42251 : CertTree := (.branch false t75060 [(2,t75061),(3,t75062),(4,t75063)])
theorem t42251_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,6,7,8,4] [] [] t42251 = true := by
  dsimp only [t42251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75060_ok,t75061_ok,t75062_ok,t75063_ok]
  decide +kernel
def t42250 : CertTree := (.conflictDup 4 6 6 8)
theorem t42250_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,6,7,0,4] [] [] t42250 = true := by
  decide +kernel
def t42249 : CertTree := (.branch false t75056 [(2,t75057),(4,t75058),(8,t75059)])
theorem t42249_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,6,7,0,4] [] [] t42249 = true := by
  dsimp only [t42249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75056_ok,t75057_ok,t75058_ok,t75059_ok]
  decide +kernel
def t42248 : CertTree := (.conflictDup 0 3 5 7)
theorem t42248_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,6,7,0,4] [] [] t42248 = true := by
  decide +kernel
def t42247 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42247_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,6,7,0,4] [8] [] t42247 = true := by
  decide +kernel
def t42246 : CertTree := (.conflictDup 4 6 8 10)
theorem t42246_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,0,8,4] [] [] t42246 = true := by
  decide +kernel
def t42245 : CertTree := (.branch false t75052 [(2,t75053),(3,t75054),(8,t75055)])
theorem t42245_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,8,0,4] [] [] t42245 = true := by
  dsimp only [t42245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75052_ok,t75053_ok,t75054_ok,t75055_ok]
  decide +kernel
def t42244 : CertTree := (.branch false t75048 [(2,t75049),(7,t75050),(8,t75051)])
theorem t42244_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,6,0,0,4] [] [] t42244 = true := by
  dsimp only [t42244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75048_ok,t75049_ok,t75050_ok,t75051_ok]
  decide +kernel
def t42243 : CertTree := (.conflictDup 0 3 5 7)
theorem t42243_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,6,0,0,4] [] [] t42243 = true := by
  decide +kernel
def t42242 : CertTree := (.dual 13 [(1,p 0xaaa520e290610828f34518828c2),(1,p 0xa94840b1c318818c2)] [])
theorem t42242_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,0,0,4] [8] [] t42242 = true := by
  decide +kernel
def t42241 : CertTree := (.branch false t75044 [(2,t75045),(4,t75046),(7,t75047)])
theorem t42241_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,0,8,4] [] [] t42241 = true := by
  dsimp only [t42241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75044_ok,t75045_ok,t75046_ok,t75047_ok]
  decide +kernel
def t42240 : CertTree := (.branch false t75040 [(2,t75041),(4,t75042),(8,t75043)])
theorem t42240_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,8,0,4] [] [] t42240 = true := by
  dsimp only [t42240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75040_ok,t75041_ok,t75042_ok,t75043_ok]
  decide +kernel
def t42239 : CertTree := (.branch false t75036 [(2,t75037),(7,t75038),(8,t75039)])
theorem t42239_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,6,0,0,4] [] [] t42239 = true := by
  dsimp only [t42239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75036_ok,t75037_ok,t75038_ok,t75039_ok]
  decide +kernel
def t42238 : CertTree := (.conflictDup 0 3 5 7)
theorem t42238_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,6,0,0,4] [] [] t42238 = true := by
  decide +kernel
def t42237 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42237_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,0,0,4] [8] [] t42237 = true := by
  decide +kernel
def t42236 : CertTree := (.branch false t75032 [(2,t75033),(3,t75034),(6,t75035)])
theorem t42236_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,0,7,8,4] [] [] t42236 = true := by
  dsimp only [t42236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75032_ok,t75033_ok,t75034_ok,t75035_ok]
  decide +kernel
def t42235 : CertTree := (.branch false t75028 [(2,t75029),(3,t75030),(8,t75031)])
theorem t42235_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,8,7,0,4] [] [] t42235 = true := by
  dsimp only [t42235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75028_ok,t75029_ok,t75030_ok,t75031_ok]
  decide +kernel
def t42234 : CertTree := (.branch false t75024 [(2,t75025),(6,t75026),(8,t75027)])
theorem t42234_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,0,7,0,4] [] [] t42234 = true := by
  dsimp only [t42234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75024_ok,t75025_ok,t75026_ok,t75027_ok]
  decide +kernel
def t42233 : CertTree := (.conflictDup 0 3 4 6)
theorem t42233_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,0,7,0,4] [] [] t42233 = true := by
  decide +kernel
def t42232 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42232_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,0,7,0,4] [8] [] t42232 = true := by
  decide +kernel
def t42231 : CertTree := (.conflictDup 5 7 8 10)
theorem t42231_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,0,8,4] [] [] t42231 = true := by
  decide +kernel
def t42230 : CertTree := (.branch false t75020 [(2,t75021),(3,t75022),(8,t75023)])
theorem t42230_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,8,0,4] [] [] t42230 = true := by
  dsimp only [t42230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75020_ok,t75021_ok,t75022_ok,t75023_ok]
  decide +kernel
def t42229 : CertTree := (.branch false t75016 [(2,t75017),(7,t75018),(8,t75019)])
theorem t42229_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,7,0,0,4] [] [] t42229 = true := by
  dsimp only [t42229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75016_ok,t75017_ok,t75018_ok,t75019_ok]
  decide +kernel
def t42228 : CertTree := (.conflictDup 0 3 4 6)
theorem t42228_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,7,0,0,4] [] [] t42228 = true := by
  decide +kernel
def t42227 : CertTree := (.dual 13 [(1,p 0xaaa520e290610828f34518828c2),(1,p 0xa94840b1c318818c2)] [])
theorem t42227_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,0,0,4] [8] [] t42227 = true := by
  decide +kernel
def t42226 : CertTree := (.branch false t75012 [(2,t75013),(6,t75014),(7,t75015)])
theorem t42226_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,0,8,4] [] [] t42226 = true := by
  dsimp only [t42226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75012_ok,t75013_ok,t75014_ok,t75015_ok]
  decide +kernel
def t42225 : CertTree := (.branch false t75008 [(2,t75009),(6,t75010),(8,t75011)])
theorem t42225_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,8,0,4] [] [] t42225 = true := by
  dsimp only [t42225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75008_ok,t75009_ok,t75010_ok,t75011_ok]
  decide +kernel
def t42224 : CertTree := (.conflictDup 3 5 5 7)
theorem t42224_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,8,0,0,4] [] [] t42224 = true := by
  decide +kernel
def t42223 : CertTree := (.conflictDup 0 3 4 6)
theorem t42223_ok : checkTreeNode 11 72 9 [1,2,8,7,6,5,0,0,0,4] [] [] t42223 = true := by
  decide +kernel
def t42222 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42222_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,0,0,4] [8] [] t42222 = true := by
  decide +kernel
def t20141 : CertTree := (.branch false t42272 [(2,t42273),(3,t42274),(4,t42275),(6,t42276)])
theorem t20141_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,6,7,4] [] [] t20141 = true := by
  dsimp only [t20141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42272_ok,t42273_ok,t42274_ok,t42275_ok,t42276_ok]
  decide +kernel
def t20140 : CertTree := (.branch false t42267 [(2,t42268),(3,t42269),(4,t42270),(8,t42271)])
theorem t20140_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,6,0,4] [] [] t20140 = true := by
  dsimp only [t20140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42267_ok,t42268_ok,t42269_ok,t42270_ok,t42271_ok]
  decide +kernel
def t20139 : CertTree := (.branch false t42262 [(2,t42263),(3,t42264),(6,t42265),(8,t42266)])
theorem t20139_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,6,0,4] [] [] t20139 = true := by
  dsimp only [t20139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42262_ok,t42263_ok,t42264_ok,t42265_ok,t42266_ok]
  decide +kernel
def t20138 : CertTree := (.branch false t42257 [(2,t42258),(4,t42259),(6,t42260),(8,t42261)])
theorem t20138_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,6,0,4] [] [] t20138 = true := by
  dsimp only [t20138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42257_ok,t42258_ok,t42259_ok,t42260_ok,t42261_ok]
  decide +kernel
def t20137 : CertTree := (.branch false t42252 [(3,t42253),(4,t42254),(6,t42255),(8,t42256)])
theorem t20137_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,6,0,4] [] [] t20137 = true := by
  dsimp only [t20137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42252_ok,t42253_ok,t42254_ok,t42255_ok,t42256_ok]
  decide +kernel
def t20136 : CertTree := (.dual 9 [(1,p 0x1529282641cc3cd24418820c2),(1,p 0x1529282239cc34d1c318818c2)] [])
theorem t20136_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,6,0,4] [7] [] t20136 = true := by
  decide +kernel
def t20135 : CertTree := (.conflictDup 5 7 8 10)
theorem t20135_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,0,7,4] [] [] t20135 = true := by
  decide +kernel
def t20134 : CertTree := (.branch false t42247 [(2,t42248),(3,t42249),(4,t42250),(8,t42251)])
theorem t20134_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,7,0,4] [] [] t20134 = true := by
  dsimp only [t20134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42247_ok,t42248_ok,t42249_ok,t42250_ok,t42251_ok]
  decide +kernel
def t20133 : CertTree := (.branch false t42242 [(2,t42243),(3,t42244),(7,t42245),(8,t42246)])
theorem t20133_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,6,0,0,4] [] [] t20133 = true := by
  dsimp only [t20133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42242_ok,t42243_ok,t42244_ok,t42245_ok,t42246_ok]
  decide +kernel
def t20132 : CertTree := (.branch false t42237 [(2,t42238),(4,t42239),(7,t42240),(8,t42241)])
theorem t20132_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,6,0,0,4] [] [] t20132 = true := by
  dsimp only [t20132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42237_ok,t42238_ok,t42239_ok,t42240_ok,t42241_ok]
  decide +kernel
def t20131 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t20131_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,6,0,0,4] [] [] t20131 = true := by
  decide +kernel
def t20130 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t20130_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,0,0,4] [7] [] t20130 = true := by
  decide +kernel
def t20129 : CertTree := (.conflictDup 4 6 8 10)
theorem t20129_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,0,7,4] [] [] t20129 = true := by
  decide +kernel
def t20128 : CertTree := (.branch false t42232 [(2,t42233),(3,t42234),(6,t42235),(8,t42236)])
theorem t20128_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,7,0,4] [] [] t20128 = true := by
  dsimp only [t20128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42232_ok,t42233_ok,t42234_ok,t42235_ok,t42236_ok]
  decide +kernel
def t20127 : CertTree := (.branch false t42227 [(2,t42228),(3,t42229),(7,t42230),(8,t42231)])
theorem t20127_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,7,0,0,4] [] [] t20127 = true := by
  dsimp only [t20127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42227_ok,t42228_ok,t42229_ok,t42230_ok,t42231_ok]
  decide +kernel
def t20126 : CertTree := (.branch false t42222 [(2,t42223),(6,t42224),(7,t42225),(8,t42226)])
theorem t20126_ok : checkTreeNode 11 72 8 [1,2,0,7,6,5,0,0,0,4] [] [] t20126 = true := by
  dsimp only [t20126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42222_ok,t42223_ok,t42224_ok,t42225_ok,t42226_ok]
  decide +kernel
def t20125 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t20125_ok : checkTreeNode 11 72 8 [1,2,7,0,6,5,0,0,0,4] [] [] t20125 = true := by
  decide +kernel
def t20124 : CertTree := (.dual 9999 [(256,p 0x1555524e610728f34618830c2),(1539,p 0x155511ce60e728d1c318818c2),(513,p 0xaa678e730d1c318818c2),(256,p 0x2a88e738b1c318818c2)] [])
theorem t20124_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,0,0,4] [7] [] t20124 = true := by
  decide +kernel
def t7190 : CertTree := (.branch false t20136 [(2,t20137),(3,t20138),(4,t20139),(6,t20140),(8,t20141)])
theorem t7190_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,6,0,4] [] [] t7190 = true := by
  dsimp only [t7190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20136_ok,t20137_ok,t20138_ok,t20139_ok,t20140_ok,t20141_ok]
  decide +kernel
def t7189 : CertTree := (.branch false t20130 [(2,t20131),(3,t20132),(4,t20133),(7,t20134),(8,t20135)])
theorem t7189_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,6,0,0,4] [] [] t7189 = true := by
  dsimp only [t7189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20130_ok,t20131_ok,t20132_ok,t20133_ok,t20134_ok,t20135_ok]
  decide +kernel
def t7188 : CertTree := (.branch false t20124 [(2,t20125),(3,t20126),(6,t20127),(7,t20128),(8,t20129)])
theorem t7188_ok : checkTreeNode 11 72 7 [1,2,0,0,6,5,0,0,0,4] [] [] t7188 = true := by
  dsimp only [t7188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20124_ok,t20125_ok,t20126_ok,t20127_ok,t20128_ok,t20129_ok]
  decide +kernel
end Pure11L72
