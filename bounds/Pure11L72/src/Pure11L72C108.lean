import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187340 : CertTree := (.conflictDup 3 5 5 8)
theorem t187340_ok : checkTreeNode 11 72 13 [1,4,0,8,9,2,12,3,7,6] [] [] t187340 = true := by
  decide +kernel
def t187339 : CertTree := (.conflictDup 1 3 7 10)
theorem t187339_ok : checkTreeNode 11 72 13 [1,4,12,8,9,2,0,3,7,6] [] [] t187339 = true := by
  decide +kernel
def t187338 : CertTree := (.dual 5 [(1,p 0x44839839ca24418818c2)] [])
theorem t187338_ok : checkTreeNode 11 72 13 [1,4,0,8,9,2,0,3,7,6] [12] [] t187338 = true := by
  decide +kernel
def t187337 : CertTree := (.conflictDup 3 6 6 9)
theorem t187337_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,12,3,6,7] [] [] t187337 = true := by
  decide +kernel
def t187336 : CertTree := (.conflictDup 1 3 7 10)
theorem t187336_ok : checkTreeNode 11 72 13 [1,4,12,11,8,2,0,3,6,7] [] [] t187336 = true := by
  decide +kernel
def t187335 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187335_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,0,3,6,7] [12] [] t187335 = true := by
  decide +kernel
def t156389 : CertTree := (.branch false t187338 [(2,t187339),(6,t187340)])
theorem t156389_ok : checkTreeNode 11 72 12 [1,4,0,8,9,2,0,3,7,6] [] [] t156389 = true := by
  dsimp only [t156389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187338_ok,t187339_ok,t187340_ok]
  decide +kernel
def t156388 : CertTree := (.conflictDup 5 8 8 10)
theorem t156388_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,11,3,10,6] [] [] t156388 = true := by
  decide +kernel
def t156387 : CertTree := (.conflictDup 0 3 8 10)
theorem t156387_ok : checkTreeNode 11 72 12 [1,4,11,8,7,2,0,3,10,6] [] [] t156387 = true := by
  decide +kernel
def t156386 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t156386_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,0,3,10,6] [11] [] t156386 = true := by
  decide +kernel
def t156385 : CertTree := (.conflictDup 5 7 8 10)
theorem t156385_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,11,3,6,7] [] [] t156385 = true := by
  decide +kernel
def t156384 : CertTree := (.branch false t187335 [(2,t187336),(6,t187337)])
theorem t156384_ok : checkTreeNode 11 72 12 [1,4,0,11,8,2,0,3,6,7] [] [] t156384 = true := by
  dsimp only [t156384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187335_ok,t187336_ok,t187337_ok]
  decide +kernel
def t156383 : CertTree := (.conflictDup 0 3 7 10)
theorem t156383_ok : checkTreeNode 11 72 12 [1,4,11,0,8,2,0,3,6,7] [] [] t156383 = true := by
  decide +kernel
def t156382 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156382_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,0,3,6,7] [11] [] t156382 = true := by
  decide +kernel
def t156381 : CertTree := (.conflictDup 5 7 8 10)
theorem t156381_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,11,3,6,7] [] [] t156381 = true := by
  decide +kernel
def t156380 : CertTree := (.conflictDup 0 3 7 10)
theorem t156380_ok : checkTreeNode 11 72 12 [1,4,11,8,10,2,0,3,6,7] [] [] t156380 = true := by
  decide +kernel
def t156379 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t156379_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,0,3,6,7] [11] [] t156379 = true := by
  decide +kernel
def t156378 : CertTree := (.conflictDup 5 7 8 10)
theorem t156378_ok : checkTreeNode 11 72 12 [1,4,10,8,0,2,11,3,6,7] [] [] t156378 = true := by
  decide +kernel
def t156377 : CertTree := (.conflictDup 4 6 8 10)
theorem t156377_ok : checkTreeNode 11 72 12 [1,4,10,8,11,2,0,3,6,7] [] [] t156377 = true := by
  decide +kernel
def t156376 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t156376_ok : checkTreeNode 11 72 12 [1,4,10,8,0,2,0,3,6,7] [11] [] t156376 = true := by
  decide +kernel
def t156375 : CertTree := (.conflictDup 5 8 8 10)
theorem t156375_ok : checkTreeNode 11 72 12 [1,4,10,0,6,2,11,3,9,7] [] [] t156375 = true := by
  decide +kernel
def t156374 : CertTree := (.conflictDup 3 6 7 10)
theorem t156374_ok : checkTreeNode 11 72 12 [1,4,10,11,6,2,0,3,9,7] [] [] t156374 = true := by
  decide +kernel
def t156373 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t156373_ok : checkTreeNode 11 72 12 [1,4,10,0,6,2,0,3,9,7] [11] [] t156373 = true := by
  decide +kernel
def t119204 : CertTree := (.advance 4 6 t156389)
theorem t119204_ok : checkTreeNode 11 72 11 [1,4,0,8,9,2,0,3,7,6] [] [] t119204 = true := by
  dsimp only [t119204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156389_ok]
  decide +kernel
def t119203 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t119203_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,10,3,8,6] [] [] t119203 = true := by
  decide +kernel
def t119202 : CertTree := (.conflictDup 3 5 7 10)
theorem t119202_ok : checkTreeNode 11 72 11 [1,4,0,10,7,2,0,3,8,6] [] [] t119202 = true := by
  decide +kernel
def t119201 : CertTree := (.conflictDup 1 3 8 10)
theorem t119201_ok : checkTreeNode 11 72 11 [1,4,10,0,7,2,0,3,8,6] [] [] t119201 = true := by
  decide +kernel
def t119200 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119200_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,0,3,8,6] [10] [] t119200 = true := by
  decide +kernel
def t119199 : CertTree := (.branch false t156386 [(2,t156387),(6,t156388)])
theorem t119199_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,0,3,10,6] [] [] t119199 = true := by
  dsimp only [t119199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156386_ok,t156387_ok,t156388_ok]
  decide +kernel
def t119198 : CertTree := (.conflictDup 3 5 5 8)
theorem t119198_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,10,3,0,6] [] [] t119198 = true := by
  decide +kernel
def t119197 : CertTree := (.conflictDup 0 3 3 5)
theorem t119197_ok : checkTreeNode 11 72 11 [1,4,10,8,7,2,0,3,0,6] [] [] t119197 = true := by
  decide +kernel
def t119196 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119196_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,0,3,0,6] [10] [] t119196 = true := by
  decide +kernel
def t119195 : CertTree := (.conflictDup 0 3 7 9)
theorem t119195_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,0,3,10,6] [] [] t119195 = true := by
  decide +kernel
def t119194 : CertTree := (.conflictDup 0 3 6 8)
theorem t119194_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,10,3,0,6] [] [] t119194 = true := by
  decide +kernel
def t119193 : CertTree := (.dual 8 [(1,p 0x2a52504c939841ca)] [])
theorem t119193_ok : checkTreeNode 11 72 11 [1,4,8,10,7,2,0,3,0,6] [] [] t119193 = true := by
  decide +kernel
def t119192 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t119192_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,0,3,0,6] [10] [] t119192 = true := by
  decide +kernel
def t119191 : CertTree := (.branch false t156382 [(2,t156383),(3,t156384),(6,t156385)])
theorem t119191_ok : checkTreeNode 11 72 11 [1,4,0,0,8,2,0,3,6,7] [] [] t119191 = true := by
  dsimp only [t119191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156382_ok,t156383_ok,t156384_ok,t156385_ok]
  decide +kernel
def t119190 : CertTree := (.conflictDup 6 8 8 10)
theorem t119190_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,10,3,6,7] [] [] t119190 = true := by
  decide +kernel
def t119189 : CertTree := (.branch false t156379 [(2,t156380),(6,t156381)])
theorem t119189_ok : checkTreeNode 11 72 11 [1,4,0,8,10,2,0,3,6,7] [] [] t119189 = true := by
  dsimp only [t119189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156379_ok,t156380_ok,t156381_ok]
  decide +kernel
def t119188 : CertTree := (.branch false t156376 [(4,t156377),(6,t156378)])
theorem t119188_ok : checkTreeNode 11 72 11 [1,4,10,8,0,2,0,3,6,7] [] [] t119188 = true := by
  dsimp only [t119188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156376_ok,t156377_ok,t156378_ok]
  decide +kernel
def t119187 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119187_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,0,3,6,7] [10] [] t119187 = true := by
  decide +kernel
def t119186 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119186_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,10,3,6,8] [] [] t119186 = true := by
  decide +kernel
def t119185 : CertTree := (.conflictDup 3 5 7 10)
theorem t119185_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,0,3,6,8] [] [] t119185 = true := by
  decide +kernel
def t119184 : CertTree := (.conflictDup 1 3 8 10)
theorem t119184_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,0,3,6,8] [] [] t119184 = true := by
  decide +kernel
def t119183 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119183_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,3,6,8] [10] [] t119183 = true := by
  decide +kernel
def t119182 : CertTree := (.conflictDup 5 7 7 9)
theorem t119182_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,10,3,9,7] [] [] t119182 = true := by
  decide +kernel
def t119181 : CertTree := (.conflictDup 3 5 8 10)
theorem t119181_ok : checkTreeNode 11 72 11 [1,4,0,10,6,2,0,3,9,7] [] [] t119181 = true := by
  decide +kernel
def t119180 : CertTree := (.branch false t156373 [(3,t156374),(6,t156375)])
theorem t119180_ok : checkTreeNode 11 72 11 [1,4,10,0,6,2,0,3,9,7] [] [] t119180 = true := by
  dsimp only [t119180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156373_ok,t156374_ok,t156375_ok]
  decide +kernel
def t119179 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119179_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,0,3,9,7] [10] [] t119179 = true := by
  decide +kernel
def t119178 : CertTree := (.conflictDup 1 3 7 9)
theorem t119178_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,3,10,7] [] [] t119178 = true := by
  decide +kernel
def t119177 : CertTree := (.conflictDup 1 3 6 8)
theorem t119177_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,10,3,0,7] [] [] t119177 = true := by
  decide +kernel
def t119176 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119176_ok : checkTreeNode 11 72 11 [1,4,9,10,6,2,0,3,0,7] [] [] t119176 = true := by
  decide +kernel
def t119175 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t119175_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,3,0,7] [10] [] t119175 = true := by
  decide +kernel
def t80747 : CertTree := (.dual 10000 [(909,p 0x22394824418820c2),(455,p 0x1e314824418820c2),(454,p 0x394a24318818c2)] [])
theorem t80747_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,9,3,7,6] [] [] t80747 = true := by
  decide +kernel
def t80746 : CertTree := (.advance 7 9 t119204)
theorem t80746_ok : checkTreeNode 11 72 10 [1,4,0,8,9,2,0,3,7,6] [] [] t80746 = true := by
  dsimp only [t80746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119204_ok]
  decide +kernel
def t80745 : CertTree := (.conflictDup 1 3 8 10)
theorem t80745_ok : checkTreeNode 11 72 10 [1,4,9,8,0,2,0,3,7,6] [] [] t80745 = true := by
  decide +kernel
def t80744 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80744_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,3,7,6] [9] [] t80744 = true := by
  decide +kernel
def t80743 : CertTree := (.branch false t119200 [(2,t119201),(3,t119202),(6,t119203)])
theorem t80743_ok : checkTreeNode 11 72 10 [1,4,0,0,7,2,0,3,8,6] [] [] t80743 = true := by
  dsimp only [t80743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119200_ok,t119201_ok,t119202_ok,t119203_ok]
  decide +kernel
def t80742 : CertTree := (.branch false t119196 [(2,t119197),(6,t119198),(8,t119199)])
theorem t80742_ok : checkTreeNode 11 72 10 [1,4,0,8,7,2,0,3,0,6] [] [] t80742 = true := by
  dsimp only [t80742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119196_ok,t119197_ok,t119198_ok,t119199_ok]
  decide +kernel
def t80741 : CertTree := (.branch false t119192 [(3,t119193),(6,t119194),(8,t119195)])
theorem t80741_ok : checkTreeNode 11 72 10 [1,4,8,0,7,2,0,3,0,6] [] [] t80741 = true := by
  dsimp only [t80741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119192_ok,t119193_ok,t119194_ok,t119195_ok]
  decide +kernel
def t80740 : CertTree := (.conflictDup 5 8 8 10)
theorem t80740_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,9,3,8,6] [] [] t80740 = true := by
  decide +kernel
def t80739 : CertTree := (.conflictDup 4 6 7 9)
theorem t80739_ok : checkTreeNode 11 72 10 [1,4,0,7,9,2,0,3,8,6] [] [] t80739 = true := by
  decide +kernel
def t80738 : CertTree := (.conflictDup 0 3 8 10)
theorem t80738_ok : checkTreeNode 11 72 10 [1,4,9,7,0,2,0,3,8,6] [] [] t80738 = true := by
  decide +kernel
def t80737 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80737_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,3,8,6] [9] [] t80737 = true := by
  decide +kernel
def t80736 : CertTree := (.conflictDup 3 5 8 10)
theorem t80736_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,3,9,6] [] [] t80736 = true := by
  decide +kernel
def t80735 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t80735_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,9,3,0,6] [] [] t80735 = true := by
  decide +kernel
def t80734 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x54a4a041ce)] [])
theorem t80734_ok : checkTreeNode 11 72 10 [1,4,9,7,8,2,0,3,0,6] [] [] t80734 = true := by
  decide +kernel
def t80733 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80733_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,3,0,6] [9] [] t80733 = true := by
  decide +kernel
def t80732 : CertTree := (.conflictDup 0 3 7 9)
theorem t80732_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,0,3,9,6] [] [] t80732 = true := by
  decide +kernel
def t80731 : CertTree := (.conflictDup 0 3 6 8)
theorem t80731_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,9,3,0,6] [] [] t80731 = true := by
  decide +kernel
def t80730 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x54a4a041ce)] [])
theorem t80730_ok : checkTreeNode 11 72 10 [1,4,7,9,8,2,0,3,0,6] [] [] t80730 = true := by
  decide +kernel
def t80729 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t80729_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,0,3,0,6] [9] [] t80729 = true := by
  decide +kernel
def t80728 : CertTree := (.advance 4 6 t119191)
theorem t80728_ok : checkTreeNode 11 72 10 [1,4,0,0,8,2,0,3,6,7] [] [] t80728 = true := by
  dsimp only [t80728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119191_ok]
  decide +kernel
def t80727 : CertTree := (.branch false t119187 [(2,t119188),(4,t119189),(6,t119190)])
theorem t80727_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,3,6,7] [] [] t80727 = true := by
  dsimp only [t80727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119187_ok,t119188_ok,t119189_ok,t119190_ok]
  decide +kernel
def t80726 : CertTree := (.branch false t119183 [(2,t119184),(4,t119185),(6,t119186)])
theorem t80726_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,3,6,8] [] [] t80726 = true := by
  dsimp only [t80726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119183_ok,t119184_ok,t119185_ok,t119186_ok]
  decide +kernel
def t80725 : CertTree := (.branch false t119179 [(2,t119180),(3,t119181),(6,t119182)])
theorem t80725_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,3,9,7] [] [] t80725 = true := by
  dsimp only [t80725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119179_ok,t119180_ok,t119181_ok,t119182_ok]
  decide +kernel
def t80724 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t80724_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,9,3,0,7] [] [] t80724 = true := by
  decide +kernel
def t80723 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t80723_ok : checkTreeNode 11 72 10 [1,4,0,9,6,2,0,3,0,7] [] [] t80723 = true := by
  decide +kernel
def t80722 : CertTree := (.branch false t119175 [(3,t119176),(6,t119177),(8,t119178)])
theorem t80722_ok : checkTreeNode 11 72 10 [1,4,9,0,6,2,0,3,0,7] [] [] t80722 = true := by
  dsimp only [t80722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119175_ok,t119176_ok,t119177_ok,t119178_ok]
  decide +kernel
def t80721 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t80721_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,3,0,7] [9] [] t80721 = true := by
  decide +kernel
def t80720 : CertTree := (.conflictDup 5 7 7 9)
theorem t80720_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,3,8,7] [] [] t80720 = true := by
  decide +kernel
def t80719 : CertTree := (.conflictDup 3 5 8 10)
theorem t80719_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,3,8,7] [] [] t80719 = true := by
  decide +kernel
def t80718 : CertTree := (.conflictDup 2 4 8 10)
theorem t80718_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,3,8,7] [] [] t80718 = true := by
  decide +kernel
def t80717 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80717_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,3,8,7] [9] [] t80717 = true := by
  decide +kernel
def t80716 : CertTree := (.conflictDup 3 6 8 10)
theorem t80716_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,0,3,9,7] [] [] t80716 = true := by
  decide +kernel
def t80715 : CertTree := (.conflictDup 3 5 5 8)
theorem t80715_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,9,3,0,7] [] [] t80715 = true := by
  decide +kernel
def t80714 : CertTree := (.conflictDup 0 3 3 5)
theorem t80714_ok : checkTreeNode 11 72 10 [1,4,9,6,8,2,0,3,0,7] [] [] t80714 = true := by
  decide +kernel
def t80713 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80713_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,0,3,0,7] [9] [] t80713 = true := by
  decide +kernel
def t80712 : CertTree := (.dual 10000 [(909,p 0x22394824418820c2),(455,p 0x1e314824418820c2),(454,p 0x394a24318818c2)] [])
theorem t80712_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,3,7,8] [] [] t80712 = true := by
  decide +kernel
def t80711 : CertTree := (.conflictDup 3 5 8 10)
theorem t80711_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,3,7,8] [] [] t80711 = true := by
  decide +kernel
def t80710 : CertTree := (.conflictDup 2 4 8 10)
theorem t80710_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,3,7,8] [] [] t80710 = true := by
  decide +kernel
def t80709 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80709_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,3,7,8] [9] [] t80709 = true := by
  decide +kernel
def t47057 : CertTree := (.conflictDup 5 8 8 10)
theorem t47057_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,3,7,6] [] [] t47057 = true := by
  decide +kernel
def t47056 : CertTree := (.conflictDup 4 6 7 9)
theorem t47056_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,3,7,6] [] [] t47056 = true := by
  decide +kernel
def t47055 : CertTree := (.branch false t80744 [(2,t80745),(4,t80746),(6,t80747)])
theorem t47055_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,3,7,6] [] [] t47055 = true := by
  dsimp only [t47055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80744_ok,t80745_ok,t80746_ok,t80747_ok]
  decide +kernel
def t47054 : CertTree := (.conflictDup 0 3 8 10)
theorem t47054_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,3,7,6] [] [] t47054 = true := by
  decide +kernel
def t47053 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47053_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,3,7,6] [8] [] t47053 = true := by
  decide +kernel
def t47052 : CertTree := (.advance 4 6 t80743)
theorem t47052_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,0,3,8,6] [] [] t47052 = true := by
  dsimp only [t47052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80743_ok]
  decide +kernel
def t47051 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t47051_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,8,3,0,6] [] [] t47051 = true := by
  decide +kernel
def t47050 : CertTree := (.advance 4 6 t80742)
theorem t47050_ok : checkTreeNode 11 72 9 [1,4,0,8,7,2,0,3,0,6] [] [] t47050 = true := by
  dsimp only [t47050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80742_ok]
  decide +kernel
def t47049 : CertTree := (.advance 4 6 t80741)
theorem t47049_ok : checkTreeNode 11 72 9 [1,4,8,0,7,2,0,3,0,6] [] [] t47049 = true := by
  dsimp only [t47049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80741_ok]
  decide +kernel
def t47048 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t47048_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,0,3,0,6] [8] [] t47048 = true := by
  decide +kernel
def t47047 : CertTree := (.branch false t80737 [(2,t80738),(4,t80739),(6,t80740)])
theorem t47047_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,3,8,6] [] [] t47047 = true := by
  dsimp only [t47047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80737_ok,t80738_ok,t80739_ok,t80740_ok]
  decide +kernel
def t47046 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(2,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t47046_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,3,0,6] [] [] t47046 = true := by
  decide +kernel
def t47045 : CertTree := (.branch false t80733 [(2,t80734),(6,t80735),(8,t80736)])
theorem t47045_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,3,0,6] [] [] t47045 = true := by
  dsimp only [t47045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80733_ok,t80734_ok,t80735_ok,t80736_ok]
  decide +kernel
def t47044 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47044_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,3,0,6] [] [] t47044 = true := by
  decide +kernel
def t47043 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t47043_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,3,0,6] [8] [] t47043 = true := by
  decide +kernel
def t47042 : CertTree := (.conflictDup 1 3 7 9)
theorem t47042_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,3,8,6] [] [] t47042 = true := by
  decide +kernel
def t47041 : CertTree := (.conflictDup 1 3 6 8)
theorem t47041_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,8,3,0,6] [] [] t47041 = true := by
  decide +kernel
def t47040 : CertTree := (.branch false t80729 [(3,t80730),(6,t80731),(8,t80732)])
theorem t47040_ok : checkTreeNode 11 72 9 [1,4,7,0,8,2,0,3,0,6] [] [] t47040 = true := by
  dsimp only [t47040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80729_ok,t80730_ok,t80731_ok,t80732_ok]
  decide +kernel
def t47039 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47039_ok : checkTreeNode 11 72 9 [1,4,7,8,0,2,0,3,0,6] [] [] t47039 = true := by
  decide +kernel
def t47038 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47038_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,3,0,6] [8] [] t47038 = true := by
  decide +kernel
def t47037 : CertTree := (.conflictDup 5 8 8 10)
theorem t47037_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,3,6,7] [] [] t47037 = true := by
  decide +kernel
def t47036 : CertTree := (.advance 7 9 t80728)
theorem t47036_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,3,6,7] [] [] t47036 = true := by
  dsimp only [t47036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80728_ok]
  decide +kernel
def t47035 : CertTree := (.advance 7 9 t80727)
theorem t47035_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,3,6,7] [] [] t47035 = true := by
  dsimp only [t47035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80727_ok]
  decide +kernel
def t47034 : CertTree := (.conflictDup 0 3 8 10)
theorem t47034_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,3,6,7] [] [] t47034 = true := by
  decide +kernel
def t47033 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47033_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,3,6,7] [8] [] t47033 = true := by
  decide +kernel
def t47032 : CertTree := (.advance 7 9 t80726)
theorem t47032_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,3,6,8] [] [] t47032 = true := by
  dsimp only [t47032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80726_ok]
  decide +kernel
def t47031 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47031_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,3,6,0] [] [] t47031 = true := by
  decide +kernel
def t47030 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t47030_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,3,6,0] [] [] t47030 = true := by
  decide +kernel
def t47029 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t47029_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,3,6,0] [] [] t47029 = true := by
  decide +kernel
def t47028 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47028_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,3,6,0] [8] [] t47028 = true := by
  decide +kernel
def t47027 : CertTree := (.dual 10000 [(769,p 0x1120e61a58841842082102),(2308,p 0x4473986922106),(1538,p 0x1a2108)] [])
theorem t47027_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,3,6,8] [] [] t47027 = true := by
  decide +kernel
def t47026 : CertTree := (.conflictDup 1 3 6 8)
theorem t47026_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,8,3,6,0] [] [] t47026 = true := by
  decide +kernel
def t47025 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t47025_ok : checkTreeNode 11 72 9 [1,4,7,0,8,2,0,3,6,0] [] [] t47025 = true := by
  decide +kernel
def t47024 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t47024_ok : checkTreeNode 11 72 9 [1,4,7,8,0,2,0,3,6,0] [] [] t47024 = true := by
  decide +kernel
def t47023 : CertTree := (.dual 30 [(1,p 0x15294914a41528e62278c41852082902),(2,p 0x15294914a41520e61e68a41842082102),(2,p 0x15294914a40f1ce61a2908),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t47023_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,3,6,0] [8] [] t47023 = true := by
  decide +kernel
def t47022 : CertTree := (.branch false t80721 [(2,t80722),(3,t80723),(6,t80724),(8,t80725)])
theorem t47022_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,0,3,0,7] [] [] t47022 = true := by
  dsimp only [t47022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80721_ok,t80722_ok,t80723_ok,t80724_ok,t80725_ok]
  decide +kernel
def t47021 : CertTree := (.branch false t80717 [(2,t80718),(4,t80719),(6,t80720)])
theorem t47021_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,3,8,7] [] [] t47021 = true := by
  dsimp only [t47021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80717_ok,t80718_ok,t80719_ok,t80720_ok]
  decide +kernel
def t47020 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t47020_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,3,0,7] [] [] t47020 = true := by
  decide +kernel
def t47019 : CertTree := (.branch false t80713 [(2,t80714),(6,t80715),(8,t80716)])
theorem t47019_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,3,0,7] [] [] t47019 = true := by
  dsimp only [t47019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80713_ok,t80714_ok,t80715_ok,t80716_ok]
  decide +kernel
def t47018 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t47018_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,3,0,7] [] [] t47018 = true := by
  decide +kernel
def t47017 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t47017_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,3,0,7] [8] [] t47017 = true := by
  decide +kernel
def t47016 : CertTree := (.branch false t80709 [(2,t80710),(4,t80711),(6,t80712)])
theorem t47016_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,3,7,8] [] [] t47016 = true := by
  dsimp only [t47016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80709_ok,t80710_ok,t80711_ok,t80712_ok]
  decide +kernel
def t47015 : CertTree := (.conflictDup 5 7 7 9)
theorem t47015_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,3,7,0] [] [] t47015 = true := by
  decide +kernel
def t47014 : CertTree := (.conflictDup 4 6 7 9)
theorem t47014_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,3,7,0] [] [] t47014 = true := by
  decide +kernel
def t47013 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t47013_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,3,7,0] [] [] t47013 = true := by
  decide +kernel
def t47012 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47012_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,3,7,0] [8] [] t47012 = true := by
  decide +kernel
def t47011 : CertTree := (.conflictDup 0 3 7 9)
theorem t47011_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,0,3,8,7] [] [] t47011 = true := by
  decide +kernel
def t47010 : CertTree := (.conflictDup 0 3 6 8)
theorem t47010_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,8,3,0,7] [] [] t47010 = true := by
  decide +kernel
def t47009 : CertTree := (.conflictDup 1 3 4 6)
theorem t47009_ok : checkTreeNode 11 72 9 [1,4,6,0,8,2,0,3,0,7] [] [] t47009 = true := by
  decide +kernel
def t47008 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t47008_ok : checkTreeNode 11 72 9 [1,4,6,8,0,2,0,3,0,7] [] [] t47008 = true := by
  decide +kernel
def t47007 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47007_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,0,3,0,7] [8] [] t47007 = true := by
  decide +kernel
def t23522 : CertTree := (.branch false t47053 [(2,t47054),(3,t47055),(4,t47056),(6,t47057)])
theorem t23522_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,3,7,6] [] [] t23522 = true := by
  dsimp only [t23522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47053_ok,t47054_ok,t47055_ok,t47056_ok,t47057_ok]
  decide +kernel
def t23521 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c44d24418820c2)] [])
theorem t23521_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,3,0,6] [] [] t23521 = true := by
  decide +kernel
def t23520 : CertTree := (.branch false t47048 [(2,t47049),(3,t47050),(6,t47051),(8,t47052)])
theorem t23520_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,3,0,6] [] [] t23520 = true := by
  dsimp only [t23520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47048_ok,t47049_ok,t47050_ok,t47051_ok,t47052_ok]
  decide +kernel
def t23519 : CertTree := (.branch false t47043 [(2,t47044),(4,t47045),(6,t47046),(8,t47047)])
theorem t23519_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,3,0,6] [] [] t23519 = true := by
  dsimp only [t23519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47043_ok,t47044_ok,t47045_ok,t47046_ok,t47047_ok]
  decide +kernel
def t23518 : CertTree := (.branch false t47038 [(3,t47039),(4,t47040),(6,t47041),(8,t47042)])
theorem t23518_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,3,0,6] [] [] t23518 = true := by
  dsimp only [t23518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47038_ok,t47039_ok,t47040_ok,t47041_ok,t47042_ok]
  decide +kernel
def t23517 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t23517_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,3,0,6] [7] [] t23517 = true := by
  decide +kernel
def t23516 : CertTree := (.branch false t47033 [(2,t47034),(3,t47035),(4,t47036),(6,t47037)])
theorem t23516_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,3,6,7] [] [] t23516 = true := by
  dsimp only [t23516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47033_ok,t47034_ok,t47035_ok,t47036_ok,t47037_ok]
  decide +kernel
def t23515 : CertTree := (.conflictDup 5 7 7 9)
theorem t23515_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,3,6,0] [] [] t23515 = true := by
  decide +kernel
def t23514 : CertTree := (.conflictDup 4 6 7 9)
theorem t23514_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,3,6,0] [] [] t23514 = true := by
  decide +kernel
def t23513 : CertTree := (.branch false t47028 [(2,t47029),(4,t47030),(6,t47031),(9,t47032)])
theorem t23513_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,3,6,0] [] [] t23513 = true := by
  dsimp only [t23513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47028_ok,t47029_ok,t47030_ok,t47031_ok,t47032_ok]
  decide +kernel
def t23512 : CertTree := (.branch false t47023 [(3,t47024),(4,t47025),(6,t47026),(9,t47027)])
theorem t23512_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,3,6,0] [] [] t23512 = true := by
  dsimp only [t23512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47023_ok,t47024_ok,t47025_ok,t47026_ok,t47027_ok]
  decide +kernel
def t23511 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t23511_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,3,6,0] [7] [] t23511 = true := by
  decide +kernel
def t23510 : CertTree := (.advance 4 6 t47022)
theorem t23510_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,3,0,7] [] [] t23510 = true := by
  dsimp only [t23510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47022_ok]
  decide +kernel
def t23509 : CertTree := (.dual 10002 [(667,p 0x15294914a41528e612729134618830c2),(166,p 0x15294914a41324e610728d24318818c2),(1334,p 0xa52818c6),(4833,p 0x5294)] [])
theorem t23509_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,3,7,0] [] [] t23509 = true := by
  decide +kernel
def t23508 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t23508_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,7,3,0,0] [] [] t23508 = true := by
  decide +kernel
def t23507 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23507_ok : checkTreeNode 11 72 8 [1,4,0,7,6,2,0,3,0,0] [] [] t23507 = true := by
  decide +kernel
def t23506 : CertTree := (.dual 9999 [(588,p 0x1554a4a0a94730939478c41862083102),(588,p 0x55529282241cc1ce51a2106),(1177,p 0xaa64a50),(4118,p 0x5294)] [])
theorem t23506_ok : checkTreeNode 11 72 8 [1,4,7,0,6,2,0,3,0,0] [] [] t23506 = true := by
  decide +kernel
def t23505 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t23505_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,3,0,0] [7] [] t23505 = true := by
  decide +kernel
def t23504 : CertTree := (.branch false t47017 [(2,t47018),(4,t47019),(6,t47020),(8,t47021)])
theorem t23504_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,3,0,7] [] [] t23504 = true := by
  dsimp only [t23504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47017_ok,t47018_ok,t47019_ok,t47020_ok,t47021_ok]
  decide +kernel
def t23503 : CertTree := (.branch false t47012 [(2,t47013),(4,t47014),(6,t47015),(9,t47016)])
theorem t23503_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,3,7,0] [] [] t23503 = true := by
  dsimp only [t23503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47012_ok,t47013_ok,t47014_ok,t47015_ok,t47016_ok]
  decide +kernel
def t23502 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t23502_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,7,3,0,0] [] [] t23502 = true := by
  decide +kernel
def t23501 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23501_ok : checkTreeNode 11 72 8 [1,4,0,6,7,2,0,3,0,0] [] [] t23501 = true := by
  decide +kernel
def t23500 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23500_ok : checkTreeNode 11 72 8 [1,4,7,6,0,2,0,3,0,0] [] [] t23500 = true := by
  decide +kernel
def t23499 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23499_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,3,0,0] [7] [] t23499 = true := by
  decide +kernel
def t23498 : CertTree := (.branch false t47007 [(3,t47008),(4,t47009),(6,t47010),(8,t47011)])
theorem t23498_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,3,0,7] [] [] t23498 = true := by
  dsimp only [t23498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47007_ok,t47008_ok,t47009_ok,t47010_ok,t47011_ok]
  decide +kernel
def t23497 : CertTree := (.conflictDup 1 3 7 9)
theorem t23497_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,3,7,0] [] [] t23497 = true := by
  decide +kernel
def t23496 : CertTree := (.conflictDup 1 3 6 8)
theorem t23496_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,7,3,0,0] [] [] t23496 = true := by
  decide +kernel
def t23495 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t23495_ok : checkTreeNode 11 72 8 [1,4,6,0,7,2,0,3,0,0] [] [] t23495 = true := by
  decide +kernel
def t23494 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23494_ok : checkTreeNode 11 72 8 [1,4,6,7,0,2,0,3,0,0] [] [] t23494 = true := by
  decide +kernel
def t23493 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t23493_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,3,0,0] [7] [] t23493 = true := by
  decide +kernel
def t9163 : CertTree := (.branch false t23517 [(2,t23518),(3,t23519),(4,t23520),(6,t23521),(8,t23522)])
theorem t9163_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,3,0,6] [] [] t9163 = true := by
  dsimp only [t9163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23517_ok,t23518_ok,t23519_ok,t23520_ok,t23521_ok,t23522_ok]
  decide +kernel
def t9162 : CertTree := (.branch false t23511 [(2,t23512),(3,t23513),(4,t23514),(6,t23515),(9,t23516)])
theorem t9162_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,3,6,0] [] [] t9162 = true := by
  dsimp only [t9162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23511_ok,t23512_ok,t23513_ok,t23514_ok,t23515_ok,t23516_ok]
  decide +kernel
def t9161 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t9161_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,6,3,0,0] [] [] t9161 = true := by
  decide +kernel
def t9160 : CertTree := (.branch false t23505 [(2,t23506),(3,t23507),(6,t23508),(8,t23509),(9,t23510)])
theorem t9160_ok : checkTreeNode 11 72 7 [1,4,0,0,6,2,0,3,0,0] [] [] t9160 = true := by
  dsimp only [t9160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23505_ok,t23506_ok,t23507_ok,t23508_ok,t23509_ok,t23510_ok]
  decide +kernel
def t9159 : CertTree := (.branch false t23499 [(2,t23500),(4,t23501),(6,t23502),(8,t23503),(9,t23504)])
theorem t9159_ok : checkTreeNode 11 72 7 [1,4,0,6,0,2,0,3,0,0] [] [] t9159 = true := by
  dsimp only [t9159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23499_ok,t23500_ok,t23501_ok,t23502_ok,t23503_ok,t23504_ok]
  decide +kernel
def t9158 : CertTree := (.branch false t23493 [(3,t23494),(4,t23495),(6,t23496),(8,t23497),(9,t23498)])
theorem t9158_ok : checkTreeNode 11 72 7 [1,4,6,0,0,2,0,3,0,0] [] [] t9158 = true := by
  dsimp only [t9158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23493_ok,t23494_ok,t23495_ok,t23496_ok,t23497_ok,t23498_ok]
  decide +kernel
def t9157 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t9157_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,3,0,0] [6] [] t9157 = true := by
  decide +kernel
def t2777 : CertTree := (.branch false t9157 [(2,t9158),(3,t9159),(4,t9160),(6,t9161),(8,t9162),(9,t9163)])
theorem t2777_ok : checkTreeNode 11 72 6 [1,4,0,0,0,2,0,3,0,0] [] [] t2777 = true := by
  dsimp only [t2777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9157_ok,t9158_ok,t9159_ok,t9160_ok,t9161_ok,t9162_ok,t9163_ok]
  decide +kernel
def t596 : CertTree := (.advance 0 2 t2777)
theorem t596_ok : checkTreeNode 11 72 5 [1,4,0,0,0,2,0,3,0,0] [] [] t596 = true := by
  dsimp only [t596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2777_ok]
  decide +kernel
end Pure11L72
