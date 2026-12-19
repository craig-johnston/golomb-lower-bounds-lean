import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229453 : CertTree := (.conflictDup 1 3 7 10)
theorem t229453_ok : checkTreeNode 11 72 17 [4,1,16,10,2,11,7,8,6,3] [] [] t229453 = true := by
  decide +kernel
def t229452 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229452_ok : checkTreeNode 11 72 17 [4,1,0,10,2,11,7,8,6,3] [16] [] t229452 = true := by
  decide +kernel
def t227594 : CertTree := (.conflictDup 1 3 7 10)
theorem t227594_ok : checkTreeNode 11 72 16 [4,1,15,12,2,8,11,7,6,3] [] [] t227594 = true := by
  decide +kernel
def t227593 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t227593_ok : checkTreeNode 11 72 16 [4,1,0,12,2,8,11,7,6,3] [15] [] t227593 = true := by
  decide +kernel
def t227592 : CertTree := (.conflictDup 1 3 7 10)
theorem t227592_ok : checkTreeNode 11 72 16 [4,1,15,8,2,12,11,7,6,3] [] [] t227592 = true := by
  decide +kernel
def t227591 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t227591_ok : checkTreeNode 11 72 16 [4,1,0,8,2,12,11,7,6,3] [15] [] t227591 = true := by
  decide +kernel
def t227590 : CertTree := (.branch false t229452 [(2,t229453)])
theorem t227590_ok : checkTreeNode 11 72 16 [4,1,0,10,2,11,7,8,6,3] [] [] t227590 = true := by
  dsimp only [t227590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229452_ok,t229453_ok]
  decide +kernel
def t227589 : CertTree := (.conflictDup 2 6 6 10)
theorem t227589_ok : checkTreeNode 11 72 16 [4,1,7,15,2,9,14,6,10,3] [] [] t227589 = true := by
  decide +kernel
def t227588 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227588_ok : checkTreeNode 11 72 16 [4,1,7,0,2,9,14,6,10,3] [15] [] t227588 = true := by
  decide +kernel
def t224137 : CertTree := (.branch false t227593 [(2,t227594)])
theorem t224137_ok : checkTreeNode 11 72 15 [4,1,0,12,2,8,11,7,6,3] [] [] t224137 = true := by
  dsimp only [t224137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227593_ok,t227594_ok]
  decide +kernel
def t224136 : CertTree := (.branch false t227591 [(2,t227592)])
theorem t224136_ok : checkTreeNode 11 72 15 [4,1,0,8,2,12,11,7,6,3] [] [] t224136 = true := by
  dsimp only [t224136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227591_ok,t227592_ok]
  decide +kernel
def t224135 : CertTree := (.advance 6 8 t227590)
theorem t224135_ok : checkTreeNode 11 72 15 [4,1,0,10,2,11,7,8,6,3] [] [] t224135 = true := by
  dsimp only [t224135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227590_ok]
  decide +kernel
def t224134 : CertTree := (.conflictDup 1 4 6 9)
theorem t224134_ok : checkTreeNode 11 72 15 [4,1,11,14,2,8,7,13,6,3] [] [] t224134 = true := by
  decide +kernel
def t224133 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224133_ok : checkTreeNode 11 72 15 [4,1,11,0,2,8,7,13,6,3] [14] [] t224133 = true := by
  decide +kernel
def t224132 : CertTree := (.conflictDup 2 4 6 8)
theorem t224132_ok : checkTreeNode 11 72 15 [4,1,7,14,2,13,10,11,6,3] [] [] t224132 = true := by
  decide +kernel
def t224131 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224131_ok : checkTreeNode 11 72 15 [4,1,7,0,2,13,10,11,6,3] [14] [] t224131 = true := by
  decide +kernel
def t224130 : CertTree := (.branch false t227588 [(3,t227589)])
theorem t224130_ok : checkTreeNode 11 72 15 [4,1,7,0,2,9,14,6,10,3] [] [] t224130 = true := by
  dsimp only [t224130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227588_ok,t227589_ok]
  decide +kernel
def t224129 : CertTree := (.conflictDup 3 5 7 9)
theorem t224129_ok : checkTreeNode 11 72 15 [4,1,7,14,2,9,0,6,10,3] [] [] t224129 = true := by
  decide +kernel
def t224128 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224128_ok : checkTreeNode 11 72 15 [4,1,7,0,2,9,0,6,10,3] [14] [] t224128 = true := by
  decide +kernel
def t215959 : CertTree := (.advance 3 5 t224137)
theorem t215959_ok : checkTreeNode 11 72 14 [4,1,0,12,2,8,11,7,6,3] [] [] t215959 = true := by
  dsimp only [t215959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224137_ok]
  decide +kernel
def t215958 : CertTree := (.advance 4 6 t224136)
theorem t215958_ok : checkTreeNode 11 72 14 [4,1,0,8,2,12,11,7,6,3] [] [] t215958 = true := by
  dsimp only [t215958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224136_ok]
  decide +kernel
def t215957 : CertTree := (.advance 7 9 t224135)
theorem t215957_ok : checkTreeNode 11 72 14 [4,1,0,10,2,11,7,8,6,3] [] [] t215957 = true := by
  dsimp only [t215957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224135_ok]
  decide +kernel
def t215956 : CertTree := (.branch false t224133 [(3,t224134)])
theorem t215956_ok : checkTreeNode 11 72 14 [4,1,11,0,2,8,7,13,6,3] [] [] t215956 = true := by
  dsimp only [t215956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224133_ok,t224134_ok]
  decide +kernel
def t215955 : CertTree := (.conflictDup 3 5 5 7)
theorem t215955_ok : checkTreeNode 11 72 14 [4,1,11,13,2,8,7,0,6,3] [] [] t215955 = true := by
  decide +kernel
def t215954 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t215954_ok : checkTreeNode 11 72 14 [4,1,11,0,2,8,7,0,6,3] [13] [] t215954 = true := by
  decide +kernel
def t215953 : CertTree := (.conflictDup 1 5 6 9)
theorem t215953_ok : checkTreeNode 11 72 14 [4,1,13,8,2,12,7,11,6,3] [] [] t215953 = true := by
  decide +kernel
def t215952 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215952_ok : checkTreeNode 11 72 14 [4,1,0,8,2,12,7,11,6,3] [13] [] t215952 = true := by
  decide +kernel
def t215951 : CertTree := (.branch false t224131 [(3,t224132)])
theorem t215951_ok : checkTreeNode 11 72 14 [4,1,7,0,2,13,10,11,6,3] [] [] t215951 = true := by
  dsimp only [t215951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224131_ok,t224132_ok]
  decide +kernel
def t215950 : CertTree := (.conflictDup 2 4 7 10)
theorem t215950_ok : checkTreeNode 11 72 14 [4,1,7,13,2,0,10,11,6,3] [] [] t215950 = true := by
  decide +kernel
def t215949 : CertTree := (.dual 2 [(1,p 0x1a318a)] [])
theorem t215949_ok : checkTreeNode 11 72 14 [4,1,7,0,2,0,10,11,6,3] [13] [] t215949 = true := by
  decide +kernel
def t215948 : CertTree := (.conflictDup 3 6 6 8)
theorem t215948_ok : checkTreeNode 11 72 14 [4,1,0,10,2,7,13,6,8,3] [] [] t215948 = true := by
  decide +kernel
def t215947 : CertTree := (.conflictDup 1 3 7 9)
theorem t215947_ok : checkTreeNode 11 72 14 [4,1,13,10,2,7,0,6,8,3] [] [] t215947 = true := by
  decide +kernel
def t215946 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t215946_ok : checkTreeNode 11 72 14 [4,1,0,10,2,7,0,6,8,3] [13] [] t215946 = true := by
  decide +kernel
def t215945 : CertTree := (.conflictDup 3 6 6 8)
theorem t215945_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,13,6,8,3] [] [] t215945 = true := by
  decide +kernel
def t215944 : CertTree := (.conflictDup 1 3 7 9)
theorem t215944_ok : checkTreeNode 11 72 14 [4,1,13,7,2,10,0,6,8,3] [] [] t215944 = true := by
  decide +kernel
def t215943 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t215943_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,0,6,8,3] [13] [] t215943 = true := by
  decide +kernel
def t215942 : CertTree := (.branch false t224128 [(3,t224129),(6,t224130)])
theorem t215942_ok : checkTreeNode 11 72 14 [4,1,7,0,2,9,0,6,10,3] [] [] t215942 = true := by
  dsimp only [t215942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224128_ok,t224129_ok,t224130_ok]
  decide +kernel
def t215941 : CertTree := (.conflictDup 6 8 8 10)
theorem t215941_ok : checkTreeNode 11 72 14 [4,1,7,0,2,9,10,6,13,3] [] [] t215941 = true := by
  decide +kernel
def t215940 : CertTree := (.conflictDup 0 4 5 8)
theorem t215940_ok : checkTreeNode 11 72 14 [4,1,7,13,2,9,10,6,0,3] [] [] t215940 = true := by
  decide +kernel
def t215939 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215939_ok : checkTreeNode 11 72 14 [4,1,7,0,2,9,10,6,0,3] [13] [] t215939 = true := by
  decide +kernel
def t199393 : CertTree := (.advance 7 9 t215959)
theorem t199393_ok : checkTreeNode 11 72 13 [4,1,0,12,2,8,11,7,6,3] [] [] t199393 = true := by
  dsimp only [t199393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215959_ok]
  decide +kernel
def t199392 : CertTree := (.conflictDup 1 3 7 9)
theorem t199392_ok : checkTreeNode 11 72 13 [4,1,12,0,2,8,11,7,6,3] [] [] t199392 = true := by
  decide +kernel
def t199391 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199391_ok : checkTreeNode 11 72 13 [4,1,0,0,2,8,11,7,6,3] [12] [] t199391 = true := by
  decide +kernel
def t199390 : CertTree := (.advance 7 9 t215958)
theorem t199390_ok : checkTreeNode 11 72 13 [4,1,0,8,2,12,11,7,6,3] [] [] t199390 = true := by
  dsimp only [t199390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215958_ok]
  decide +kernel
def t199389 : CertTree := (.conflictDup 1 3 7 9)
theorem t199389_ok : checkTreeNode 11 72 13 [4,1,12,8,2,0,11,7,6,3] [] [] t199389 = true := by
  decide +kernel
def t199388 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199388_ok : checkTreeNode 11 72 13 [4,1,0,8,2,0,11,7,6,3] [12] [] t199388 = true := by
  decide +kernel
def t199387 : CertTree := (.advance 4 6 t215957)
theorem t199387_ok : checkTreeNode 11 72 13 [4,1,0,10,2,11,7,8,6,3] [] [] t199387 = true := by
  dsimp only [t199387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215957_ok]
  decide +kernel
def t199386 : CertTree := (.conflictDup 3 6 7 10)
theorem t199386_ok : checkTreeNode 11 72 13 [4,1,0,11,2,8,7,12,6,3] [] [] t199386 = true := by
  decide +kernel
def t199385 : CertTree := (.conflictDup 0 3 4 7)
theorem t199385_ok : checkTreeNode 11 72 13 [4,1,12,11,2,8,7,0,6,3] [] [] t199385 = true := by
  decide +kernel
def t199384 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c718828c2)] [])
theorem t199384_ok : checkTreeNode 11 72 13 [4,1,0,11,2,8,7,0,6,3] [12] [] t199384 = true := by
  decide +kernel
def t199383 : CertTree := (.branch false t215954 [(3,t215955),(7,t215956)])
theorem t199383_ok : checkTreeNode 11 72 13 [4,1,11,0,2,8,7,0,6,3] [] [] t199383 = true := by
  dsimp only [t199383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215954_ok,t215955_ok,t215956_ok]
  decide +kernel
def t199382 : CertTree := (.branch false t215952 [(2,t215953)])
theorem t199382_ok : checkTreeNode 11 72 13 [4,1,0,8,2,12,7,11,6,3] [] [] t199382 = true := by
  dsimp only [t199382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215952_ok,t215953_ok]
  decide +kernel
def t199381 : CertTree := (.conflictDup 2 4 7 10)
theorem t199381_ok : checkTreeNode 11 72 13 [4,1,12,8,2,0,7,11,6,3] [] [] t199381 = true := by
  decide +kernel
def t199380 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199380_ok : checkTreeNode 11 72 13 [4,1,0,8,2,0,7,11,6,3] [12] [] t199380 = true := by
  decide +kernel
def t199379 : CertTree := (.conflictDup 3 6 7 10)
theorem t199379_ok : checkTreeNode 11 72 13 [4,1,0,8,2,11,7,12,6,3] [] [] t199379 = true := by
  decide +kernel
def t199378 : CertTree := (.conflictDup 2 4 4 7)
theorem t199378_ok : checkTreeNode 11 72 13 [4,1,12,8,2,11,7,0,6,3] [] [] t199378 = true := by
  decide +kernel
def t199377 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199377_ok : checkTreeNode 11 72 13 [4,1,0,8,2,11,7,0,6,3] [12] [] t199377 = true := by
  decide +kernel
def t199376 : CertTree := (.branch false t215949 [(3,t215950),(5,t215951)])
theorem t199376_ok : checkTreeNode 11 72 13 [4,1,7,0,2,0,10,11,6,3] [] [] t199376 = true := by
  dsimp only [t199376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215949_ok,t215950_ok,t215951_ok]
  decide +kernel
def t199375 : CertTree := (.conflictDup 4 6 6 8)
theorem t199375_ok : checkTreeNode 11 72 13 [4,1,0,9,2,12,8,6,7,3] [] [] t199375 = true := by
  decide +kernel
def t199374 : CertTree := (.conflictDup 1 3 7 9)
theorem t199374_ok : checkTreeNode 11 72 13 [4,1,12,9,2,0,8,6,7,3] [] [] t199374 = true := by
  decide +kernel
def t199373 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199373_ok : checkTreeNode 11 72 13 [4,1,0,9,2,0,8,6,7,3] [12] [] t199373 = true := by
  decide +kernel
def t199372 : CertTree := (.conflictDup 4 7 7 9)
theorem t199372_ok : checkTreeNode 11 72 13 [4,1,0,8,2,9,7,6,12,3] [] [] t199372 = true := by
  decide +kernel
def t199371 : CertTree := (.conflictDup 1 3 6 8)
theorem t199371_ok : checkTreeNode 11 72 13 [4,1,12,8,2,9,7,6,0,3] [] [] t199371 = true := by
  decide +kernel
def t199370 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t199370_ok : checkTreeNode 11 72 13 [4,1,0,8,2,9,7,6,0,3] [12] [] t199370 = true := by
  decide +kernel
def t199369 : CertTree := (.branch false t215946 [(2,t215947),(6,t215948)])
theorem t199369_ok : checkTreeNode 11 72 13 [4,1,0,10,2,7,0,6,8,3] [] [] t199369 = true := by
  dsimp only [t199369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215946_ok,t215947_ok,t215948_ok]
  decide +kernel
def t199368 : CertTree := (.conflictDup 4 6 7 9)
theorem t199368_ok : checkTreeNode 11 72 13 [4,1,0,7,2,12,10,6,8,3] [] [] t199368 = true := by
  decide +kernel
def t199367 : CertTree := (.conflictDup 0 3 7 10)
theorem t199367_ok : checkTreeNode 11 72 13 [4,1,12,7,2,0,10,6,8,3] [] [] t199367 = true := by
  decide +kernel
def t199366 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199366_ok : checkTreeNode 11 72 13 [4,1,0,7,2,0,10,6,8,3] [12] [] t199366 = true := by
  decide +kernel
def t199365 : CertTree := (.branch false t215943 [(2,t215944),(6,t215945)])
theorem t199365_ok : checkTreeNode 11 72 13 [4,1,0,7,2,10,0,6,8,3] [] [] t199365 = true := by
  dsimp only [t199365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215943_ok,t215944_ok,t215945_ok]
  decide +kernel
def t199364 : CertTree := (.advance 8 10 t215942)
theorem t199364_ok : checkTreeNode 11 72 13 [4,1,7,0,2,9,0,6,10,3] [] [] t199364 = true := by
  dsimp only [t199364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215942_ok]
  decide +kernel
def t199363 : CertTree := (.branch false t215939 [(3,t215940),(8,t215941)])
theorem t199363_ok : checkTreeNode 11 72 13 [4,1,7,0,2,9,10,6,0,3] [] [] t199363 = true := by
  dsimp only [t199363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215939_ok,t215940_ok,t215941_ok]
  decide +kernel
def t172157 : CertTree := (.conflictDup 3 5 7 9)
theorem t172157_ok : checkTreeNode 11 72 12 [4,1,0,11,2,10,8,7,6,3] [] [] t172157 = true := by
  decide +kernel
def t172156 : CertTree := (.conflictDup 0 3 7 10)
theorem t172156_ok : checkTreeNode 11 72 12 [4,1,11,0,2,10,8,7,6,3] [] [] t172156 = true := by
  decide +kernel
def t172155 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t172155_ok : checkTreeNode 11 72 12 [4,1,0,0,2,10,8,7,6,3] [11] [] t172155 = true := by
  decide +kernel
def t172154 : CertTree := (.conflictDup 4 6 7 9)
theorem t172154_ok : checkTreeNode 11 72 12 [4,1,0,10,2,11,8,7,6,3] [] [] t172154 = true := by
  decide +kernel
def t172153 : CertTree := (.conflictDup 0 3 7 10)
theorem t172153_ok : checkTreeNode 11 72 12 [4,1,11,10,2,0,8,7,6,3] [] [] t172153 = true := by
  decide +kernel
def t172152 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172152_ok : checkTreeNode 11 72 12 [4,1,0,10,2,0,8,7,6,3] [11] [] t172152 = true := by
  decide +kernel
def t172151 : CertTree := (.branch false t199391 [(2,t199392),(3,t199393)])
theorem t172151_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,11,7,6,3] [] [] t172151 = true := by
  dsimp only [t172151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199391_ok,t199392_ok,t199393_ok]
  decide +kernel
def t172150 : CertTree := (.conflictDup 3 5 7 9)
theorem t172150_ok : checkTreeNode 11 72 12 [4,1,0,11,2,8,0,7,6,3] [] [] t172150 = true := by
  decide +kernel
def t172149 : CertTree := (.conflictDup 0 3 7 10)
theorem t172149_ok : checkTreeNode 11 72 12 [4,1,11,0,2,8,0,7,6,3] [] [] t172149 = true := by
  decide +kernel
def t172148 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t172148_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,0,7,6,3] [11] [] t172148 = true := by
  decide +kernel
def t172147 : CertTree := (.branch false t199388 [(2,t199389),(5,t199390)])
theorem t172147_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,11,7,6,3] [] [] t172147 = true := by
  dsimp only [t172147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199388_ok,t199389_ok,t199390_ok]
  decide +kernel
def t172146 : CertTree := (.conflictDup 4 6 7 9)
theorem t172146_ok : checkTreeNode 11 72 12 [4,1,0,8,2,11,0,7,6,3] [] [] t172146 = true := by
  decide +kernel
def t172145 : CertTree := (.conflictDup 0 3 7 10)
theorem t172145_ok : checkTreeNode 11 72 12 [4,1,11,8,2,0,0,7,6,3] [] [] t172145 = true := by
  decide +kernel
def t172144 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t172144_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,0,7,6,3] [11] [] t172144 = true := by
  decide +kernel
def t172143 : CertTree := (.advance 3 5 t199387)
theorem t172143_ok : checkTreeNode 11 72 12 [4,1,0,10,2,11,7,8,6,3] [] [] t172143 = true := by
  dsimp only [t172143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199387_ok]
  decide +kernel
def t172142 : CertTree := (.conflictDup 1 5 6 10)
theorem t172142_ok : checkTreeNode 11 72 12 [4,1,11,10,2,0,7,8,6,3] [] [] t172142 = true := by
  decide +kernel
def t172141 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172141_ok : checkTreeNode 11 72 12 [4,1,0,10,2,0,7,8,6,3] [11] [] t172141 = true := by
  decide +kernel
def t172140 : CertTree := (.conflictDup 4 7 7 9)
theorem t172140_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,7,11,6,3] [] [] t172140 = true := by
  decide +kernel
def t172139 : CertTree := (.branch false t199384 [(2,t199385),(7,t199386)])
theorem t172139_ok : checkTreeNode 11 72 12 [4,1,0,11,2,8,7,0,6,3] [] [] t172139 = true := by
  dsimp only [t172139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199384_ok,t199385_ok,t199386_ok]
  decide +kernel
def t172138 : CertTree := (.advance 1 3 t199383)
theorem t172138_ok : checkTreeNode 11 72 12 [4,1,11,0,2,8,7,0,6,3] [] [] t172138 = true := by
  dsimp only [t172138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199383_ok]
  decide +kernel
def t172137 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t172137_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,7,0,6,3] [11] [] t172137 = true := by
  decide +kernel
def t172136 : CertTree := (.branch false t199380 [(2,t199381),(5,t199382)])
theorem t172136_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,7,11,6,3] [] [] t172136 = true := by
  dsimp only [t172136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199380_ok,t199381_ok,t199382_ok]
  decide +kernel
def t172135 : CertTree := (.branch false t199377 [(2,t199378),(7,t199379)])
theorem t172135_ok : checkTreeNode 11 72 12 [4,1,0,8,2,11,7,0,6,3] [] [] t172135 = true := by
  dsimp only [t172135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199377_ok,t199378_ok,t199379_ok]
  decide +kernel
def t172134 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t172134_ok : checkTreeNode 11 72 12 [4,1,11,8,2,0,7,0,6,3] [] [] t172134 = true := by
  decide +kernel
def t172133 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t172133_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,7,0,6,3] [11] [] t172133 = true := by
  decide +kernel
def t172132 : CertTree := (.advance 0 3 t199376)
theorem t172132_ok : checkTreeNode 11 72 12 [4,1,7,0,2,0,10,11,6,3] [] [] t172132 = true := by
  dsimp only [t172132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199376_ok]
  decide +kernel
def t172131 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t172131_ok : checkTreeNode 11 72 12 [4,1,7,0,2,11,10,0,6,3] [] [] t172131 = true := by
  decide +kernel
def t172130 : CertTree := (.dual 4 [(1,p 0x2a420e3c63143188)] [])
theorem t172130_ok : checkTreeNode 11 72 12 [4,1,7,11,2,0,10,0,6,3] [] [] t172130 = true := by
  decide +kernel
def t172129 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t172129_ok : checkTreeNode 11 72 12 [4,1,7,0,2,0,10,0,6,3] [11] [] t172129 = true := by
  decide +kernel
def t172128 : CertTree := (.branch false t199373 [(2,t199374),(5,t199375)])
theorem t172128_ok : checkTreeNode 11 72 12 [4,1,0,9,2,0,8,6,7,3] [] [] t172128 = true := by
  dsimp only [t172128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199373_ok,t199374_ok,t199375_ok]
  decide +kernel
def t172127 : CertTree := (.conflictDup 5 7 7 10)
theorem t172127_ok : checkTreeNode 11 72 12 [4,1,0,8,2,11,7,6,9,3] [] [] t172127 = true := by
  decide +kernel
def t172126 : CertTree := (.conflictDup 1 3 8 10)
theorem t172126_ok : checkTreeNode 11 72 12 [4,1,11,8,2,0,7,6,9,3] [] [] t172126 = true := by
  decide +kernel
def t172125 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172125_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,7,6,9,3] [11] [] t172125 = true := by
  decide +kernel
def t172124 : CertTree := (.branch false t199370 [(2,t199371),(8,t199372)])
theorem t172124_ok : checkTreeNode 11 72 12 [4,1,0,8,2,9,7,6,0,3] [] [] t172124 = true := by
  dsimp only [t172124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199370_ok,t199371_ok,t199372_ok]
  decide +kernel
def t172123 : CertTree := (.advance 3 5 t199369)
theorem t172123_ok : checkTreeNode 11 72 12 [4,1,0,10,2,7,0,6,8,3] [] [] t172123 = true := by
  dsimp only [t172123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199369_ok]
  decide +kernel
def t172122 : CertTree := (.conflictDup 6 8 8 10)
theorem t172122_ok : checkTreeNode 11 72 12 [4,1,0,10,2,7,8,6,11,3] [] [] t172122 = true := by
  decide +kernel
def t172121 : CertTree := (.conflictDup 2 4 5 8)
theorem t172121_ok : checkTreeNode 11 72 12 [4,1,11,10,2,7,8,6,0,3] [] [] t172121 = true := by
  decide +kernel
def t172120 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172120_ok : checkTreeNode 11 72 12 [4,1,0,10,2,7,8,6,0,3] [11] [] t172120 = true := by
  decide +kernel
def t172119 : CertTree := (.conflictDup 3 6 7 9)
theorem t172119_ok : checkTreeNode 11 72 12 [4,1,0,8,2,7,0,6,11,3] [] [] t172119 = true := by
  decide +kernel
def t172118 : CertTree := (.conflictDup 3 6 6 8)
theorem t172118_ok : checkTreeNode 11 72 12 [4,1,0,8,2,7,11,6,0,3] [] [] t172118 = true := by
  decide +kernel
def t172117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t172117_ok : checkTreeNode 11 72 12 [4,1,11,8,2,7,0,6,0,3] [] [] t172117 = true := by
  decide +kernel
def t172116 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t172116_ok : checkTreeNode 11 72 12 [4,1,0,8,2,7,0,6,0,3] [11] [] t172116 = true := by
  decide +kernel
def t172115 : CertTree := (.branch false t199366 [(2,t199367),(5,t199368)])
theorem t172115_ok : checkTreeNode 11 72 12 [4,1,0,7,2,0,10,6,8,3] [] [] t172115 = true := by
  dsimp only [t172115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199366_ok,t199367_ok,t199368_ok]
  decide +kernel
def t172114 : CertTree := (.advance 4 6 t199365)
theorem t172114_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,0,6,8,3] [] [] t172114 = true := by
  dsimp only [t172114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199365_ok]
  decide +kernel
def t172113 : CertTree := (.conflictDup 4 6 8 10)
theorem t172113_ok : checkTreeNode 11 72 12 [4,1,0,7,2,11,8,6,10,3] [] [] t172113 = true := by
  decide +kernel
def t172112 : CertTree := (.conflictDup 1 4 7 10)
theorem t172112_ok : checkTreeNode 11 72 12 [4,1,11,7,2,0,8,6,10,3] [] [] t172112 = true := by
  decide +kernel
def t172111 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172111_ok : checkTreeNode 11 72 12 [4,1,0,7,2,0,8,6,10,3] [11] [] t172111 = true := by
  decide +kernel
def t172110 : CertTree := (.conflictDup 6 8 8 10)
theorem t172110_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,8,6,11,3] [] [] t172110 = true := by
  decide +kernel
def t172109 : CertTree := (.conflictDup 2 4 5 7)
theorem t172109_ok : checkTreeNode 11 72 12 [4,1,11,7,2,10,8,6,0,3] [] [] t172109 = true := by
  decide +kernel
def t172108 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172108_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,8,6,0,3] [11] [] t172108 = true := by
  decide +kernel
def t172107 : CertTree := (.conflictDup 3 6 7 9)
theorem t172107_ok : checkTreeNode 11 72 12 [4,1,0,7,2,8,0,6,11,3] [] [] t172107 = true := by
  decide +kernel
def t172106 : CertTree := (.conflictDup 3 6 6 8)
theorem t172106_ok : checkTreeNode 11 72 12 [4,1,0,7,2,8,11,6,0,3] [] [] t172106 = true := by
  decide +kernel
def t172105 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t172105_ok : checkTreeNode 11 72 12 [4,1,11,7,2,8,0,6,0,3] [] [] t172105 = true := by
  decide +kernel
def t172104 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t172104_ok : checkTreeNode 11 72 12 [4,1,0,7,2,8,0,6,0,3] [11] [] t172104 = true := by
  decide +kernel
def t172103 : CertTree := (.conflictDup 4 6 8 10)
theorem t172103_ok : checkTreeNode 11 72 12 [4,1,7,0,2,11,9,6,10,3] [] [] t172103 = true := by
  decide +kernel
def t172102 : CertTree := (.conflictDup 3 5 8 10)
theorem t172102_ok : checkTreeNode 11 72 12 [4,1,7,11,2,0,9,6,10,3] [] [] t172102 = true := by
  decide +kernel
def t172101 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172101_ok : checkTreeNode 11 72 12 [4,1,7,0,2,0,9,6,10,3] [11] [] t172101 = true := by
  decide +kernel
def t172100 : CertTree := (.advance 0 3 t199364)
theorem t172100_ok : checkTreeNode 11 72 12 [4,1,7,0,2,9,0,6,10,3] [] [] t172100 = true := by
  dsimp only [t172100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199364_ok]
  decide +kernel
def t172099 : CertTree := (.advance 0 3 t199363)
theorem t172099_ok : checkTreeNode 11 72 12 [4,1,7,0,2,9,10,6,0,3] [] [] t172099 = true := by
  dsimp only [t172099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199363_ok]
  decide +kernel
def t136863 : CertTree := (.branch false t172155 [(2,t172156),(3,t172157)])
theorem t136863_ok : checkTreeNode 11 72 11 [4,1,0,0,2,10,8,7,6,3] [] [] t136863 = true := by
  dsimp only [t136863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172155_ok,t172156_ok,t172157_ok]
  decide +kernel
def t136862 : CertTree := (.branch false t172152 [(2,t172153),(5,t172154)])
theorem t136862_ok : checkTreeNode 11 72 11 [4,1,0,10,2,0,8,7,6,3] [] [] t136862 = true := by
  dsimp only [t136862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172152_ok,t172153_ok,t172154_ok]
  decide +kernel
def t136861 : CertTree := (.conflictDup 0 3 6 8)
theorem t136861_ok : checkTreeNode 11 72 11 [4,1,10,0,2,0,8,7,6,3] [] [] t136861 = true := by
  decide +kernel
def t136860 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136860_ok : checkTreeNode 11 72 11 [4,1,0,0,2,0,8,7,6,3] [10] [] t136860 = true := by
  decide +kernel
def t136859 : CertTree := (.branch false t172148 [(2,t172149),(3,t172150),(6,t172151)])
theorem t136859_ok : checkTreeNode 11 72 11 [4,1,0,0,2,8,0,7,6,3] [] [] t136859 = true := by
  dsimp only [t136859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172148_ok,t172149_ok,t172150_ok,t172151_ok]
  decide +kernel
def t136858 : CertTree := (.branch false t172144 [(2,t172145),(5,t172146),(6,t172147)])
theorem t136858_ok : checkTreeNode 11 72 11 [4,1,0,8,2,0,0,7,6,3] [] [] t136858 = true := by
  dsimp only [t136858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172144_ok,t172145_ok,t172146_ok,t172147_ok]
  decide +kernel
def t136857 : CertTree := (.conflictDup 5 7 7 10)
theorem t136857_ok : checkTreeNode 11 72 11 [4,1,0,0,2,10,7,8,6,3] [] [] t136857 = true := by
  decide +kernel
def t136856 : CertTree := (.branch false t172141 [(2,t172142),(5,t172143)])
theorem t136856_ok : checkTreeNode 11 72 11 [4,1,0,10,2,0,7,8,6,3] [] [] t136856 = true := by
  dsimp only [t136856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172141_ok,t172142_ok,t172143_ok]
  decide +kernel
def t136855 : CertTree := (.conflictDup 0 3 6 8)
theorem t136855_ok : checkTreeNode 11 72 11 [4,1,10,0,2,0,7,8,6,3] [] [] t136855 = true := by
  decide +kernel
def t136854 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136854_ok : checkTreeNode 11 72 11 [4,1,0,0,2,0,7,8,6,3] [10] [] t136854 = true := by
  decide +kernel
def t136853 : CertTree := (.branch false t172137 [(2,t172138),(3,t172139),(7,t172140)])
theorem t136853_ok : checkTreeNode 11 72 11 [4,1,0,0,2,8,7,0,6,3] [] [] t136853 = true := by
  dsimp only [t136853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172137_ok,t172138_ok,t172139_ok,t172140_ok]
  decide +kernel
def t136852 : CertTree := (.branch false t172133 [(2,t172134),(5,t172135),(7,t172136)])
theorem t136852_ok : checkTreeNode 11 72 11 [4,1,0,8,2,0,7,0,6,3] [] [] t136852 = true := by
  dsimp only [t136852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172133_ok,t172134_ok,t172135_ok,t172136_ok]
  decide +kernel
def t136851 : CertTree := (.dual 2 [(1,p 0xf3463142908)] [])
theorem t136851_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,0,10,6,3] [] [] t136851 = true := by
  decide +kernel
def t136850 : CertTree := (.branch false t172129 [(3,t172130),(5,t172131),(7,t172132)])
theorem t136850_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,10,0,6,3] [] [] t136850 = true := by
  dsimp only [t136850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172129_ok,t172130_ok,t172131_ok,t172132_ok]
  decide +kernel
def t136849 : CertTree := (.conflictDup 0 3 4 6)
theorem t136849_ok : checkTreeNode 11 72 11 [4,1,7,0,2,10,0,0,6,3] [] [] t136849 = true := by
  decide +kernel
def t136848 : CertTree := (.conflictDup 0 3 3 5)
theorem t136848_ok : checkTreeNode 11 72 11 [4,1,7,10,2,0,0,0,6,3] [] [] t136848 = true := by
  decide +kernel
def t136847 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t136847_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,0,0,6,3] [10] [] t136847 = true := by
  decide +kernel
def t136846 : CertTree := (.advance 3 5 t172128)
theorem t136846_ok : checkTreeNode 11 72 11 [4,1,0,9,2,0,8,6,7,3] [] [] t136846 = true := by
  dsimp only [t136846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172128_ok]
  decide +kernel
def t136845 : CertTree := (.branch false t172125 [(2,t172126),(5,t172127)])
theorem t136845_ok : checkTreeNode 11 72 11 [4,1,0,8,2,0,7,6,9,3] [] [] t136845 = true := by
  dsimp only [t136845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172125_ok,t172126_ok,t172127_ok]
  decide +kernel
def t136844 : CertTree := (.advance 4 6 t172124)
theorem t136844_ok : checkTreeNode 11 72 11 [4,1,0,8,2,9,7,6,0,3] [] [] t136844 = true := by
  dsimp only [t136844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172124_ok]
  decide +kernel
def t136843 : CertTree := (.conflictDup 5 7 7 10)
theorem t136843_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,10,6,8,3] [] [] t136843 = true := by
  decide +kernel
def t136842 : CertTree := (.advance 8 10 t172123)
theorem t136842_ok : checkTreeNode 11 72 11 [4,1,0,10,2,7,0,6,8,3] [] [] t136842 = true := by
  dsimp only [t136842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172123_ok]
  decide +kernel
def t136841 : CertTree := (.conflictDup 1 3 8 10)
theorem t136841_ok : checkTreeNode 11 72 11 [4,1,10,0,2,7,0,6,8,3] [] [] t136841 = true := by
  decide +kernel
def t136840 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136840_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,0,6,8,3] [10] [] t136840 = true := by
  decide +kernel
def t136839 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t136839_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,8,6,10,3] [] [] t136839 = true := by
  decide +kernel
def t136838 : CertTree := (.branch false t172120 [(2,t172121),(8,t172122)])
theorem t136838_ok : checkTreeNode 11 72 11 [4,1,0,10,2,7,8,6,0,3] [] [] t136838 = true := by
  dsimp only [t136838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172120_ok,t172121_ok,t172122_ok]
  decide +kernel
def t136837 : CertTree := (.conflictDup 0 3 5 7)
theorem t136837_ok : checkTreeNode 11 72 11 [4,1,10,0,2,7,8,6,0,3] [] [] t136837 = true := by
  decide +kernel
def t136836 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136836_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,8,6,0,3] [10] [] t136836 = true := by
  decide +kernel
def t136835 : CertTree := (.branch false t172116 [(2,t172117),(6,t172118),(8,t172119)])
theorem t136835_ok : checkTreeNode 11 72 11 [4,1,0,8,2,7,0,6,0,3] [] [] t136835 = true := by
  dsimp only [t136835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172116_ok,t172117_ok,t172118_ok,t172119_ok]
  decide +kernel
def t136834 : CertTree := (.advance 8 10 t172115)
theorem t136834_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,10,6,8,3] [] [] t136834 = true := by
  dsimp only [t136834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172115_ok]
  decide +kernel
def t136833 : CertTree := (.advance 8 10 t172114)
theorem t136833_ok : checkTreeNode 11 72 11 [4,1,0,7,2,10,0,6,8,3] [] [] t136833 = true := by
  dsimp only [t136833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172114_ok]
  decide +kernel
def t136832 : CertTree := (.conflictDup 1 3 8 10)
theorem t136832_ok : checkTreeNode 11 72 11 [4,1,10,7,2,0,0,6,8,3] [] [] t136832 = true := by
  decide +kernel
def t136831 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136831_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,0,6,8,3] [10] [] t136831 = true := by
  decide +kernel
def t136830 : CertTree := (.branch false t172111 [(2,t172112),(5,t172113)])
theorem t136830_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,8,6,10,3] [] [] t136830 = true := by
  dsimp only [t136830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172111_ok,t172112_ok,t172113_ok]
  decide +kernel
def t136829 : CertTree := (.branch false t172108 [(2,t172109),(8,t172110)])
theorem t136829_ok : checkTreeNode 11 72 11 [4,1,0,7,2,10,8,6,0,3] [] [] t136829 = true := by
  dsimp only [t136829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172108_ok,t172109_ok,t172110_ok]
  decide +kernel
def t136828 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136828_ok : checkTreeNode 11 72 11 [4,1,10,7,2,0,8,6,0,3] [] [] t136828 = true := by
  decide +kernel
def t136827 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136827_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,8,6,0,3] [10] [] t136827 = true := by
  decide +kernel
def t136826 : CertTree := (.branch false t172104 [(2,t172105),(6,t172106),(8,t172107)])
theorem t136826_ok : checkTreeNode 11 72 11 [4,1,0,7,2,8,0,6,0,3] [] [] t136826 = true := by
  dsimp only [t136826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172104_ok,t172105_ok,t172106_ok,t172107_ok]
  decide +kernel
def t136825 : CertTree := (.branch false t172101 [(3,t172102),(5,t172103)])
theorem t136825_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,9,6,10,3] [] [] t136825 = true := by
  dsimp only [t136825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172101_ok,t172102_ok,t172103_ok]
  decide +kernel
def t136824 : CertTree := (.conflictDup 0 3 4 6)
theorem t136824_ok : checkTreeNode 11 72 11 [4,1,7,0,2,10,9,6,0,3] [] [] t136824 = true := by
  decide +kernel
def t136823 : CertTree := (.conflictDup 0 3 3 5)
theorem t136823_ok : checkTreeNode 11 72 11 [4,1,7,10,2,0,9,6,0,3] [] [] t136823 = true := by
  decide +kernel
def t136822 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136822_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,9,6,0,3] [10] [] t136822 = true := by
  decide +kernel
def t136821 : CertTree := (.advance 4 6 t172100)
theorem t136821_ok : checkTreeNode 11 72 11 [4,1,7,0,2,9,0,6,10,3] [] [] t136821 = true := by
  dsimp only [t136821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172100_ok]
  decide +kernel
def t136820 : CertTree := (.advance 4 6 t172099)
theorem t136820_ok : checkTreeNode 11 72 11 [4,1,7,0,2,9,10,6,0,3] [] [] t136820 = true := by
  dsimp only [t136820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172099_ok]
  decide +kernel
def t136819 : CertTree := (.conflictDup 0 3 3 5)
theorem t136819_ok : checkTreeNode 11 72 11 [4,1,7,10,2,9,0,6,0,3] [] [] t136819 = true := by
  decide +kernel
def t136818 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t136818_ok : checkTreeNode 11 72 11 [4,1,7,0,2,9,0,6,0,3] [10] [] t136818 = true := by
  decide +kernel
def t98202 : CertTree := (.dual 4 [(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108)] [])
theorem t98202_ok : checkTreeNode 11 72 10 [3,1,6,0,0,2,0,8,9,5] [] [] t98202 = true := by
  decide +kernel
def t98201 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t98201_ok : checkTreeNode 11 72 10 [3,1,6,0,0,2,9,8,0,5] [] [] t98201 = true := by
  decide +kernel
def t98200 : CertTree := (.dual 9999 [(588,p 0x54a4a0992730839478c41862083102),(2353,p 0x4a523c73982108),(4118,p 0x4a52)] [])
theorem t98200_ok : checkTreeNode 11 72 10 [3,1,6,0,9,2,0,8,0,5] [] [] t98200 = true := by
  decide +kernel
def t98199 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t98199_ok : checkTreeNode 11 72 10 [3,1,6,9,0,2,0,8,0,5] [] [] t98199 = true := by
  decide +kernel
def t98198 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98198_ok : checkTreeNode 11 72 10 [3,1,6,0,0,2,0,8,0,5] [9] [] t98198 = true := by
  decide +kernel
def t97941 : CertTree := (.branch false t136860 [(2,t136861),(3,t136862),(5,t136863)])
theorem t97941_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,8,7,6,3] [] [] t97941 = true := by
  dsimp only [t97941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136860_ok,t136861_ok,t136862_ok,t136863_ok]
  decide +kernel
def t97940 : CertTree := (.advance 4 6 t136859)
theorem t97940_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,0,7,6,3] [] [] t97940 = true := by
  dsimp only [t97940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136859_ok]
  decide +kernel
def t97939 : CertTree := (.advance 3 5 t136858)
theorem t97939_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,0,7,6,3] [] [] t97939 = true := by
  dsimp only [t97939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136858_ok]
  decide +kernel
def t97938 : CertTree := (.branch false t136854 [(2,t136855),(3,t136856),(5,t136857)])
theorem t97938_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,7,8,6,3] [] [] t97938 = true := by
  dsimp only [t97938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136854_ok,t136855_ok,t136856_ok,t136857_ok]
  decide +kernel
def t97937 : CertTree := (.advance 4 6 t136853)
theorem t97937_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,7,0,6,3] [] [] t97937 = true := by
  dsimp only [t97937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136853_ok]
  decide +kernel
def t97936 : CertTree := (.advance 3 5 t136852)
theorem t97936_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,7,0,6,3] [] [] t97936 = true := by
  dsimp only [t97936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136852_ok]
  decide +kernel
def t97935 : CertTree := (.branch false t136847 [(3,t136848),(5,t136849),(6,t136850),(7,t136851)])
theorem t97935_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,0,0,6,3] [] [] t97935 = true := by
  dsimp only [t97935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136847_ok,t136848_ok,t136849_ok,t136850_ok,t136851_ok]
  decide +kernel
def t97934 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t97934_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,8,6,7,3] [] [] t97934 = true := by
  decide +kernel
def t97933 : CertTree := (.advance 8 10 t136846)
theorem t97933_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,8,6,7,3] [] [] t97933 = true := by
  dsimp only [t97933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136846_ok]
  decide +kernel
def t97932 : CertTree := (.conflictDup 1 3 8 10)
theorem t97932_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,8,6,7,3] [] [] t97932 = true := by
  decide +kernel
def t97931 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97931_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,8,6,7,3] [9] [] t97931 = true := by
  decide +kernel
def t97930 : CertTree := (.conflictDup 4 6 8 10)
theorem t97930_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,7,6,8,3] [] [] t97930 = true := by
  decide +kernel
def t97929 : CertTree := (.conflictDup 3 5 8 10)
theorem t97929_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,7,6,8,3] [] [] t97929 = true := by
  decide +kernel
def t97928 : CertTree := (.conflictDup 0 3 7 9)
theorem t97928_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,7,6,8,3] [] [] t97928 = true := by
  decide +kernel
def t97927 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97927_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,7,6,8,3] [9] [] t97927 = true := by
  decide +kernel
def t97926 : CertTree := (.conflictDup 5 7 7 9)
theorem t97926_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,7,6,9,3] [] [] t97926 = true := by
  decide +kernel
def t97925 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t97925_ok : checkTreeNode 11 72 10 [4,1,0,9,2,8,7,6,0,3] [] [] t97925 = true := by
  decide +kernel
def t97924 : CertTree := (.conflictDup 1 3 4 6)
theorem t97924_ok : checkTreeNode 11 72 10 [4,1,9,0,2,8,7,6,0,3] [] [] t97924 = true := by
  decide +kernel
def t97923 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97923_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,7,6,0,3] [9] [] t97923 = true := by
  decide +kernel
def t97922 : CertTree := (.advance 3 5 t136845)
theorem t97922_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,7,6,9,3] [] [] t97922 = true := by
  dsimp only [t97922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136845_ok]
  decide +kernel
def t97921 : CertTree := (.advance 3 5 t136844)
theorem t97921_ok : checkTreeNode 11 72 10 [4,1,0,8,2,9,7,6,0,3] [] [] t97921 = true := by
  dsimp only [t97921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136844_ok]
  decide +kernel
def t97920 : CertTree := (.conflictDup 1 3 3 5)
theorem t97920_ok : checkTreeNode 11 72 10 [4,1,9,8,2,0,7,6,0,3] [] [] t97920 = true := by
  decide +kernel
def t97919 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97919_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,7,6,0,3] [9] [] t97919 = true := by
  decide +kernel
def t97918 : CertTree := (.branch false t136840 [(2,t136841),(3,t136842),(6,t136843)])
theorem t97918_ok : checkTreeNode 11 72 10 [4,1,0,0,2,7,0,6,8,3] [] [] t97918 = true := by
  dsimp only [t97918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136840_ok,t136841_ok,t136842_ok,t136843_ok]
  decide +kernel
def t97917 : CertTree := (.branch false t136836 [(2,t136837),(3,t136838),(8,t136839)])
theorem t97917_ok : checkTreeNode 11 72 10 [4,1,0,0,2,7,8,6,0,3] [] [] t97917 = true := by
  dsimp only [t97917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136836_ok,t136837_ok,t136838_ok,t136839_ok]
  decide +kernel
def t97916 : CertTree := (.advance 3 5 t136835)
theorem t97916_ok : checkTreeNode 11 72 10 [4,1,0,8,2,7,0,6,0,3] [] [] t97916 = true := by
  dsimp only [t97916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136835_ok]
  decide +kernel
def t97915 : CertTree := (.branch false t136831 [(2,t136832),(5,t136833),(6,t136834)])
theorem t97915_ok : checkTreeNode 11 72 10 [4,1,0,7,2,0,0,6,8,3] [] [] t97915 = true := by
  dsimp only [t97915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136831_ok,t136832_ok,t136833_ok,t136834_ok]
  decide +kernel
def t97914 : CertTree := (.branch false t136827 [(2,t136828),(5,t136829),(8,t136830)])
theorem t97914_ok : checkTreeNode 11 72 10 [4,1,0,7,2,0,8,6,0,3] [] [] t97914 = true := by
  dsimp only [t97914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136827_ok,t136828_ok,t136829_ok,t136830_ok]
  decide +kernel
def t97913 : CertTree := (.advance 4 6 t136826)
theorem t97913_ok : checkTreeNode 11 72 10 [4,1,0,7,2,8,0,6,0,3] [] [] t97913 = true := by
  dsimp only [t97913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136826_ok]
  decide +kernel
def t97912 : CertTree := (.conflictDup 0 3 8 10)
theorem t97912_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,0,6,9,3] [] [] t97912 = true := by
  decide +kernel
def t97911 : CertTree := (.branch false t136822 [(3,t136823),(5,t136824),(8,t136825)])
theorem t97911_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,9,6,0,3] [] [] t97911 = true := by
  dsimp only [t97911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136822_ok,t136823_ok,t136824_ok,t136825_ok]
  decide +kernel
def t97910 : CertTree := (.branch false t136818 [(3,t136819),(6,t136820),(8,t136821)])
theorem t97910_ok : checkTreeNode 11 72 10 [4,1,7,0,2,9,0,6,0,3] [] [] t97910 = true := by
  dsimp only [t97910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136818_ok,t136819_ok,t136820_ok,t136821_ok]
  decide +kernel
def t97909 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97909_ok : checkTreeNode 11 72 10 [4,1,7,9,2,0,0,6,0,3] [] [] t97909 = true := by
  decide +kernel
def t97908 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97908_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,0,6,0,3] [9] [] t97908 = true := by
  decide +kernel
def t60288 : CertTree := (.dual 10000 [(556,p 0x4d120e61a58841842082102),(555,p 0x4cf1ce61a58841842082102),(556,p 0x2678e730d24420c2104),(2777,p 0x44f1ce61a2108)] [])
theorem t60288_ok : checkTreeNode 11 72 9 [3,1,6,0,0,2,0,0,8,5] [] [] t60288 = true := by
  decide +kernel
def t60287 : CertTree := (.branch false t98198 [(3,t98199),(4,t98200),(6,t98201),(8,t98202)])
theorem t60287_ok : checkTreeNode 11 72 9 [3,1,6,0,0,2,0,8,0,5] [] [] t60287 = true := by
  dsimp only [t60287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98198_ok,t98199_ok,t98200_ok,t98201_ok,t98202_ok]
  decide +kernel
def t60286 : CertTree := (.conflictDup 0 3 5 7)
theorem t60286_ok : checkTreeNode 11 72 9 [3,1,6,0,0,2,8,0,0,5] [] [] t60286 = true := by
  decide +kernel
def t60285 : CertTree := (.conflictDup 0 3 4 6)
theorem t60285_ok : checkTreeNode 11 72 9 [3,1,6,0,8,2,0,0,0,5] [] [] t60285 = true := by
  decide +kernel
def t60284 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t60284_ok : checkTreeNode 11 72 9 [3,1,6,8,0,2,0,0,0,5] [] [] t60284 = true := by
  decide +kernel
def t60283 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t60283_ok : checkTreeNode 11 72 9 [3,1,6,0,0,2,0,0,0,5] [8] [] t60283 = true := by
  decide +kernel
def t60086 : CertTree := (.advance 8 10 t97941)
theorem t60086_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,8,7,6,3] [] [] t60086 = true := by
  dsimp only [t60086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97941_ok]
  decide +kernel
def t60085 : CertTree := (.advance 8 10 t97940)
theorem t60085_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,0,7,6,3] [] [] t60085 = true := by
  dsimp only [t60085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97940_ok]
  decide +kernel
def t60084 : CertTree := (.advance 8 10 t97939)
theorem t60084_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,0,7,6,3] [] [] t60084 = true := by
  dsimp only [t60084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97939_ok]
  decide +kernel
def t60083 : CertTree := (.conflictDup 1 3 8 10)
theorem t60083_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,0,7,6,3] [] [] t60083 = true := by
  decide +kernel
def t60082 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60082_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,0,7,6,3] [8] [] t60082 = true := by
  decide +kernel
def t60081 : CertTree := (.advance 8 10 t97938)
theorem t60081_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,8,6,3] [] [] t60081 = true := by
  dsimp only [t60081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97938_ok]
  decide +kernel
def t60080 : CertTree := (.advance 8 10 t97937)
theorem t60080_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,7,0,6,3] [] [] t60080 = true := by
  dsimp only [t60080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97937_ok]
  decide +kernel
def t60079 : CertTree := (.advance 8 10 t97936)
theorem t60079_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,7,0,6,3] [] [] t60079 = true := by
  dsimp only [t60079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97936_ok]
  decide +kernel
def t60078 : CertTree := (.conflictDup 1 3 8 10)
theorem t60078_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,7,0,6,3] [] [] t60078 = true := by
  decide +kernel
def t60077 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60077_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,0,6,3] [8] [] t60077 = true := by
  decide +kernel
def t60076 : CertTree := (.advance 8 10 t97935)
theorem t60076_ok : checkTreeNode 11 72 9 [4,1,7,0,2,0,0,0,6,3] [] [] t60076 = true := by
  dsimp only [t60076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97935_ok]
  decide +kernel
def t60075 : CertTree := (.branch false t97931 [(2,t97932),(3,t97933),(5,t97934)])
theorem t60075_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,8,6,7,3] [] [] t60075 = true := by
  dsimp only [t60075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97931_ok,t97932_ok,t97933_ok,t97934_ok]
  decide +kernel
def t60074 : CertTree := (.conflictDup 4 6 8 10)
theorem t60074_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,0,6,7,3] [] [] t60074 = true := by
  decide +kernel
def t60073 : CertTree := (.conflictDup 3 5 8 10)
theorem t60073_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,0,6,7,3] [] [] t60073 = true := by
  decide +kernel
def t60072 : CertTree := (.conflictDup 0 3 7 9)
theorem t60072_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,0,6,7,3] [] [] t60072 = true := by
  decide +kernel
def t60071 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60071_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,0,6,7,3] [8] [] t60071 = true := by
  decide +kernel
def t60070 : CertTree := (.branch false t97927 [(2,t97928),(3,t97929),(5,t97930)])
theorem t60070_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,6,8,3] [] [] t60070 = true := by
  dsimp only [t60070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97927_ok,t97928_ok,t97929_ok,t97930_ok]
  decide +kernel
def t60069 : CertTree := (.branch false t97923 [(2,t97924),(3,t97925),(8,t97926)])
theorem t60069_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,7,6,0,3] [] [] t60069 = true := by
  dsimp only [t60069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97923_ok,t97924_ok,t97925_ok,t97926_ok]
  decide +kernel
def t60068 : CertTree := (.branch false t97919 [(2,t97920),(5,t97921),(8,t97922)])
theorem t60068_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,7,6,0,3] [] [] t60068 = true := by
  dsimp only [t60068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97919_ok,t97920_ok,t97921_ok,t97922_ok]
  decide +kernel
def t60067 : CertTree := (.conflictDup 0 3 6 8)
theorem t60067_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,7,6,0,3] [] [] t60067 = true := by
  decide +kernel
def t60066 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60066_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,6,0,3] [8] [] t60066 = true := by
  decide +kernel
def t60065 : CertTree := (.advance 4 6 t97918)
theorem t60065_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,0,6,8,3] [] [] t60065 = true := by
  dsimp only [t60065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97918_ok]
  decide +kernel
def t60064 : CertTree := (.advance 4 6 t97917)
theorem t60064_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,8,6,0,3] [] [] t60064 = true := by
  dsimp only [t60064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97917_ok]
  decide +kernel
def t60063 : CertTree := (.advance 4 6 t97916)
theorem t60063_ok : checkTreeNode 11 72 9 [4,1,0,8,2,7,0,6,0,3] [] [] t60063 = true := by
  dsimp only [t60063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97916_ok]
  decide +kernel
def t60062 : CertTree := (.conflictDup 1 3 4 6)
theorem t60062_ok : checkTreeNode 11 72 9 [4,1,8,0,2,7,0,6,0,3] [] [] t60062 = true := by
  decide +kernel
def t60061 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60061_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,0,6,0,3] [8] [] t60061 = true := by
  decide +kernel
def t60060 : CertTree := (.advance 3 5 t97915)
theorem t60060_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,0,6,8,3] [] [] t60060 = true := by
  dsimp only [t60060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97915_ok]
  decide +kernel
def t60059 : CertTree := (.advance 3 5 t97914)
theorem t60059_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,8,6,0,3] [] [] t60059 = true := by
  dsimp only [t60059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97914_ok]
  decide +kernel
def t60058 : CertTree := (.advance 3 5 t97913)
theorem t60058_ok : checkTreeNode 11 72 9 [4,1,0,7,2,8,0,6,0,3] [] [] t60058 = true := by
  dsimp only [t60058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97913_ok]
  decide +kernel
def t60057 : CertTree := (.conflictDup 1 3 3 5)
theorem t60057_ok : checkTreeNode 11 72 9 [4,1,8,7,2,0,0,6,0,3] [] [] t60057 = true := by
  decide +kernel
def t60056 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t60056_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,0,6,0,3] [8] [] t60056 = true := by
  decide +kernel
def t60055 : CertTree := (.branch false t97908 [(3,t97909),(5,t97910),(6,t97911),(8,t97912)])
theorem t60055_ok : checkTreeNode 11 72 9 [4,1,7,0,2,0,0,6,0,3] [] [] t60055 = true := by
  dsimp only [t60055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97908_ok,t97909_ok,t97910_ok,t97911_ok,t97912_ok]
  decide +kernel
def t30718 : CertTree := (.branch false t60283 [(3,t60284),(4,t60285),(6,t60286),(7,t60287),(8,t60288)])
theorem t30718_ok : checkTreeNode 11 72 8 [3,1,6,0,0,2,0,0,0,5] [] [] t30718 = true := by
  dsimp only [t30718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60283_ok,t60284_ok,t60285_ok,t60286_ok,t60287_ok,t60288_ok]
  decide +kernel
def t30590 : CertTree := (.branch false t60082 [(2,t60083),(3,t60084),(5,t60085),(6,t60086)])
theorem t30590_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,7,6,3] [] [] t30590 = true := by
  dsimp only [t30590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60082_ok,t60083_ok,t60084_ok,t60085_ok,t60086_ok]
  decide +kernel
def t30589 : CertTree := (.branch false t60077 [(2,t60078),(3,t60079),(5,t60080),(7,t60081)])
theorem t30589_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,7,0,6,3] [] [] t30589 = true := by
  dsimp only [t30589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60077_ok,t60078_ok,t60079_ok,t60080_ok,t60081_ok]
  decide +kernel
def t30588 : CertTree := (.conflictDup 4 6 8 10)
theorem t30588_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,0,0,6,3] [] [] t30588 = true := by
  decide +kernel
def t30587 : CertTree := (.conflictDup 3 5 8 10)
theorem t30587_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,0,0,6,3] [] [] t30587 = true := by
  decide +kernel
def t30586 : CertTree := (.advance 1 3 t60076)
theorem t30586_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,0,0,6,3] [] [] t30586 = true := by
  dsimp only [t30586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60076_ok]
  decide +kernel
def t30585 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30585_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,0,6,3] [7] [] t30585 = true := by
  decide +kernel
def t30584 : CertTree := (.branch false t60071 [(2,t60072),(3,t60073),(5,t60074),(6,t60075)])
theorem t30584_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,6,7,3] [] [] t30584 = true := by
  dsimp only [t30584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60071_ok,t60072_ok,t60073_ok,t60074_ok,t60075_ok]
  decide +kernel
def t30583 : CertTree := (.branch false t60066 [(2,t60067),(3,t60068),(5,t60069),(8,t60070)])
theorem t30583_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,7,6,0,3] [] [] t30583 = true := by
  dsimp only [t30583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60066_ok,t60067_ok,t60068_ok,t60069_ok,t60070_ok]
  decide +kernel
def t30582 : CertTree := (.branch false t60061 [(2,t60062),(3,t60063),(6,t60064),(8,t60065)])
theorem t30582_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,0,6,0,3] [] [] t30582 = true := by
  dsimp only [t30582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60061_ok,t60062_ok,t60063_ok,t60064_ok,t60065_ok]
  decide +kernel
def t30581 : CertTree := (.branch false t60056 [(2,t60057),(5,t60058),(6,t60059),(8,t60060)])
theorem t30581_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,0,6,0,3] [] [] t30581 = true := by
  dsimp only [t30581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60056_ok,t60057_ok,t60058_ok,t60059_ok,t60060_ok]
  decide +kernel
def t30580 : CertTree := (.advance 1 3 t60055)
theorem t30580_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,0,6,0,3] [] [] t30580 = true := by
  dsimp only [t30580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60055_ok]
  decide +kernel
def t30579 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30579_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,6,0,3] [7] [] t30579 = true := by
  decide +kernel
def t12758 : CertTree := (.advance 1 3 t30718)
theorem t12758_ok : checkTreeNode 11 72 7 [3,1,6,0,0,2,0,0,0,5] [] [] t12758 = true := by
  dsimp only [t12758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30718_ok]
  decide +kernel
def t12757 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t12757_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,0,0,5] [6] [] t12757 = true := by
  decide +kernel
def t12671 : CertTree := (.branch false t30585 [(2,t30586),(3,t30587),(5,t30588),(6,t30589),(7,t30590)])
theorem t12671_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,0,6,3] [] [] t12671 = true := by
  dsimp only [t12671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30585_ok,t30586_ok,t30587_ok,t30588_ok,t30589_ok,t30590_ok]
  decide +kernel
def t12670 : CertTree := (.branch false t30579 [(2,t30580),(3,t30581),(5,t30582),(6,t30583),(8,t30584)])
theorem t12670_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,6,0,3] [] [] t12670 = true := by
  dsimp only [t12670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30579_ok,t30580_ok,t30581_ok,t30582_ok,t30583_ok,t30584_ok]
  decide +kernel
end Pure11L72
