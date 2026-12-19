import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224273 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224273_ok : checkTreeNode 11 72 15 [6,1,0,12,5,4,14,2,8,3] [] [] t224273 = true := by
  decide +kernel
def t224272 : CertTree := (.conflictDup 0 3 3 6)
theorem t224272_ok : checkTreeNode 11 72 15 [6,1,14,12,5,4,0,2,8,3] [] [] t224272 = true := by
  decide +kernel
def t224271 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224271_ok : checkTreeNode 11 72 15 [6,1,0,12,5,4,0,2,8,3] [14] [] t224271 = true := by
  decide +kernel
def t216416 : CertTree := (.branch false t224271 [(2,t224272),(6,t224273)])
theorem t216416_ok : checkTreeNode 11 72 14 [6,1,0,12,5,4,0,2,8,3] [] [] t216416 = true := by
  dsimp only [t216416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224271_ok,t224272_ok,t224273_ok]
  decide +kernel
def t216415 : CertTree := (.conflictDup 4 6 6 8)
theorem t216415_ok : checkTreeNode 11 72 14 [5,1,0,8,11,4,13,2,7,3] [] [] t216415 = true := by
  decide +kernel
def t216414 : CertTree := (.conflictDup 0 3 3 5)
theorem t216414_ok : checkTreeNode 11 72 14 [5,1,13,8,11,4,0,2,7,3] [] [] t216414 = true := by
  decide +kernel
def t216413 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216413_ok : checkTreeNode 11 72 14 [5,1,0,8,11,4,0,2,7,3] [13] [] t216413 = true := by
  decide +kernel
def t200238 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t200238_ok : checkTreeNode 11 72 13 [6,1,0,0,5,4,12,2,8,3] [] [] t200238 = true := by
  decide +kernel
def t200237 : CertTree := (.advance 7 10 t216416)
theorem t200237_ok : checkTreeNode 11 72 13 [6,1,0,12,5,4,0,2,8,3] [] [] t200237 = true := by
  dsimp only [t200237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216416_ok]
  decide +kernel
def t200236 : CertTree := (.conflictDup 1 3 7 10)
theorem t200236_ok : checkTreeNode 11 72 13 [6,1,12,0,5,4,0,2,8,3] [] [] t200236 = true := by
  decide +kernel
def t200235 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200235_ok : checkTreeNode 11 72 13 [6,1,0,0,5,4,0,2,8,3] [12] [] t200235 = true := by
  decide +kernel
def t200234 : CertTree := (.branch false t216413 [(2,t216414),(6,t216415)])
theorem t200234_ok : checkTreeNode 11 72 13 [5,1,0,8,11,4,0,2,7,3] [] [] t200234 = true := by
  dsimp only [t200234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216413_ok,t216414_ok,t216415_ok]
  decide +kernel
def t173201 : CertTree := (.branch false t200235 [(2,t200236),(3,t200237),(6,t200238)])
theorem t173201_ok : checkTreeNode 11 72 12 [6,1,0,0,5,4,0,2,8,3] [] [] t173201 = true := by
  dsimp only [t173201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200235_ok,t200236_ok,t200237_ok,t200238_ok]
  decide +kernel
def t173200 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173200_ok : checkTreeNode 11 72 12 [5,1,0,8,0,4,11,2,7,3] [] [] t173200 = true := by
  decide +kernel
def t173199 : CertTree := (.advance 7 10 t200234)
theorem t173199_ok : checkTreeNode 11 72 12 [5,1,0,8,11,4,0,2,7,3] [] [] t173199 = true := by
  dsimp only [t173199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200234_ok]
  decide +kernel
def t173198 : CertTree := (.conflictDup 1 3 7 10)
theorem t173198_ok : checkTreeNode 11 72 12 [5,1,11,8,0,4,0,2,7,3] [] [] t173198 = true := by
  decide +kernel
def t173197 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173197_ok : checkTreeNode 11 72 12 [5,1,0,8,0,4,0,2,7,3] [11] [] t173197 = true := by
  decide +kernel
def t138432 : CertTree := (.advance 8 10 t173201)
theorem t138432_ok : checkTreeNode 11 72 11 [6,1,0,0,5,4,0,2,8,3] [] [] t138432 = true := by
  dsimp only [t138432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173201_ok]
  decide +kernel
def t138431 : CertTree := (.conflictDup 3 5 8 10)
theorem t138431_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,0,2,10,3] [] [] t138431 = true := by
  decide +kernel
def t138430 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138430_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,10,2,0,3] [] [] t138430 = true := by
  decide +kernel
def t138429 : CertTree := (.conflictDup 0 3 3 6)
theorem t138429_ok : checkTreeNode 11 72 11 [6,1,10,8,5,4,0,2,0,3] [] [] t138429 = true := by
  decide +kernel
def t138428 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t138428_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,0,2,0,3] [10] [] t138428 = true := by
  decide +kernel
def t138427 : CertTree := (.branch false t173197 [(2,t173198),(4,t173199),(6,t173200)])
theorem t138427_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,0,2,7,3] [] [] t138427 = true := by
  dsimp only [t138427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173197_ok,t173198_ok,t173199_ok,t173200_ok]
  decide +kernel
def t138426 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t138426_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,0,2,10,3] [] [] t138426 = true := by
  decide +kernel
def t138425 : CertTree := (.conflictDup 0 3 5 7)
theorem t138425_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,10,2,0,3] [] [] t138425 = true := by
  decide +kernel
def t138424 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t138424_ok : checkTreeNode 11 72 11 [5,1,8,10,7,4,0,2,0,3] [] [] t138424 = true := by
  decide +kernel
def t138423 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138423_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,0,2,0,3] [10] [] t138423 = true := by
  decide +kernel
def t99678 : CertTree := (.advance 7 9 t138432)
theorem t99678_ok : checkTreeNode 11 72 10 [6,1,0,0,5,4,0,2,8,3] [] [] t99678 = true := by
  dsimp only [t99678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138432_ok]
  decide +kernel
def t99677 : CertTree := (.branch false t138428 [(2,t138429),(6,t138430),(8,t138431)])
theorem t99677_ok : checkTreeNode 11 72 10 [6,1,0,8,5,4,0,2,0,3] [] [] t99677 = true := by
  dsimp only [t99677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138428_ok,t138429_ok,t138430_ok,t138431_ok]
  decide +kernel
def t99676 : CertTree := (.conflictDup 6 8 8 10)
theorem t99676_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,9,2,8,3] [] [] t99676 = true := by
  decide +kernel
def t99675 : CertTree := (.conflictDup 4 6 7 10)
theorem t99675_ok : checkTreeNode 11 72 10 [6,1,0,5,9,4,0,2,8,3] [] [] t99675 = true := by
  decide +kernel
def t99674 : CertTree := (.conflictDup 1 3 7 9)
theorem t99674_ok : checkTreeNode 11 72 10 [6,1,9,5,0,4,0,2,8,3] [] [] t99674 = true := by
  decide +kernel
def t99673 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99673_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,0,2,8,3] [9] [] t99673 = true := by
  decide +kernel
def t99672 : CertTree := (.conflictDup 4 6 8 10)
theorem t99672_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,0,2,9,3] [] [] t99672 = true := by
  decide +kernel
def t99671 : CertTree := (.conflictDup 3 5 5 7)
theorem t99671_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,9,2,0,3] [] [] t99671 = true := by
  decide +kernel
def t99670 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99670_ok : checkTreeNode 11 72 10 [6,1,9,5,8,4,0,2,0,3] [] [] t99670 = true := by
  decide +kernel
def t99669 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99669_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,0,2,0,3] [9] [] t99669 = true := by
  decide +kernel
def t99668 : CertTree := (.advance 8 10 t138427)
theorem t99668_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,0,2,7,3] [] [] t99668 = true := by
  dsimp only [t99668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138427_ok]
  decide +kernel
def t99667 : CertTree := (.conflictDup 4 6 7 9)
theorem t99667_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,0,2,9,3] [] [] t99667 = true := by
  decide +kernel
def t99666 : CertTree := (.conflictDup 4 6 6 8)
theorem t99666_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,9,2,0,3] [] [] t99666 = true := by
  decide +kernel
def t99665 : CertTree := (.conflictDup 0 3 3 5)
theorem t99665_ok : checkTreeNode 11 72 10 [5,1,9,8,7,4,0,2,0,3] [] [] t99665 = true := by
  decide +kernel
def t99664 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99664_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,0,2,0,3] [9] [] t99664 = true := by
  decide +kernel
def t99663 : CertTree := (.branch false t138423 [(3,t138424),(6,t138425),(8,t138426)])
theorem t99663_ok : checkTreeNode 11 72 10 [5,1,8,0,7,4,0,2,0,3] [] [] t99663 = true := by
  dsimp only [t99663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138423_ok,t138424_ok,t138425_ok,t138426_ok]
  decide +kernel
def t99662 : CertTree := (.conflictDup 6 8 8 10)
theorem t99662_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,9,2,8,3] [] [] t99662 = true := by
  decide +kernel
def t99661 : CertTree := (.conflictDup 4 6 7 10)
theorem t99661_ok : checkTreeNode 11 72 10 [5,1,0,7,9,4,0,2,8,3] [] [] t99661 = true := by
  decide +kernel
def t99660 : CertTree := (.conflictDup 1 3 7 9)
theorem t99660_ok : checkTreeNode 11 72 10 [5,1,9,7,0,4,0,2,8,3] [] [] t99660 = true := by
  decide +kernel
def t99659 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99659_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,0,2,8,3] [9] [] t99659 = true := by
  decide +kernel
def t99658 : CertTree := (.conflictDup 4 6 8 10)
theorem t99658_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,0,2,9,3] [] [] t99658 = true := by
  decide +kernel
def t99657 : CertTree := (.conflictDup 3 5 5 8)
theorem t99657_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,9,2,0,3] [] [] t99657 = true := by
  decide +kernel
def t99656 : CertTree := (.conflictDup 0 3 3 5)
theorem t99656_ok : checkTreeNode 11 72 10 [5,1,9,7,8,4,0,2,0,3] [] [] t99656 = true := by
  decide +kernel
def t99655 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99655_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,0,2,0,3] [9] [] t99655 = true := by
  decide +kernel
def t99654 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t99654_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,0,2,9,3] [] [] t99654 = true := by
  decide +kernel
def t99653 : CertTree := (.conflictDup 0 3 5 7)
theorem t99653_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,9,2,0,3] [] [] t99653 = true := by
  decide +kernel
def t99652 : CertTree := (.conflictDup 0 3 4 6)
theorem t99652_ok : checkTreeNode 11 72 10 [5,1,7,0,9,4,0,2,0,3] [] [] t99652 = true := by
  decide +kernel
def t99651 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99651_ok : checkTreeNode 11 72 10 [5,1,7,9,0,4,0,2,0,3] [] [] t99651 = true := by
  decide +kernel
def t99650 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99650_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,0,2,0,3] [9] [] t99650 = true := by
  decide +kernel
def t61459 : CertTree := (.advance 4 6 t99678)
theorem t61459_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,0,2,8,3] [] [] t61459 = true := by
  dsimp only [t61459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99678_ok]
  decide +kernel
def t61458 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61458_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,8,2,0,3] [] [] t61458 = true := by
  decide +kernel
def t61457 : CertTree := (.advance 4 6 t99677)
theorem t61457_ok : checkTreeNode 11 72 9 [6,1,0,8,5,4,0,2,0,3] [] [] t61457 = true := by
  dsimp only [t61457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99677_ok]
  decide +kernel
def t61456 : CertTree := (.conflictDup 1 3 4 6)
theorem t61456_ok : checkTreeNode 11 72 9 [6,1,8,0,5,4,0,2,0,3] [] [] t61456 = true := by
  decide +kernel
def t61455 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61455_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,0,2,0,3] [8] [] t61455 = true := by
  decide +kernel
def t61454 : CertTree := (.branch false t99673 [(2,t99674),(4,t99675),(6,t99676)])
theorem t61454_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,0,2,8,3] [] [] t61454 = true := by
  dsimp only [t61454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99673_ok,t99674_ok,t99675_ok,t99676_ok]
  decide +kernel
def t61453 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61453_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,8,2,0,3] [] [] t61453 = true := by
  decide +kernel
def t61452 : CertTree := (.branch false t99669 [(2,t99670),(6,t99671),(8,t99672)])
theorem t61452_ok : checkTreeNode 11 72 9 [6,1,0,5,8,4,0,2,0,3] [] [] t61452 = true := by
  dsimp only [t61452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99669_ok,t99670_ok,t99671_ok,t99672_ok]
  decide +kernel
def t61451 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61451_ok : checkTreeNode 11 72 9 [6,1,8,5,0,4,0,2,0,3] [] [] t61451 = true := by
  decide +kernel
def t61450 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61450_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,0,2,0,3] [8] [] t61450 = true := by
  decide +kernel
def t61449 : CertTree := (.conflictDup 6 8 8 10)
theorem t61449_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,8,2,7,3] [] [] t61449 = true := by
  decide +kernel
def t61448 : CertTree := (.conflictDup 4 6 7 10)
theorem t61448_ok : checkTreeNode 11 72 9 [5,1,0,0,8,4,0,2,7,3] [] [] t61448 = true := by
  decide +kernel
def t61447 : CertTree := (.advance 7 9 t99668)
theorem t61447_ok : checkTreeNode 11 72 9 [5,1,0,8,0,4,0,2,7,3] [] [] t61447 = true := by
  dsimp only [t61447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99668_ok]
  decide +kernel
def t61446 : CertTree := (.conflictDup 1 3 7 9)
theorem t61446_ok : checkTreeNode 11 72 9 [5,1,8,0,0,4,0,2,7,3] [] [] t61446 = true := by
  decide +kernel
def t61445 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61445_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,0,2,7,3] [8] [] t61445 = true := by
  decide +kernel
def t61444 : CertTree := (.conflictDup 4 6 8 10)
theorem t61444_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,0,2,8,3] [] [] t61444 = true := by
  decide +kernel
def t61443 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t61443_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,8,2,0,3] [] [] t61443 = true := by
  decide +kernel
def t61442 : CertTree := (.branch false t99664 [(2,t99665),(6,t99666),(8,t99667)])
theorem t61442_ok : checkTreeNode 11 72 9 [5,1,0,8,7,4,0,2,0,3] [] [] t61442 = true := by
  dsimp only [t61442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99664_ok,t99665_ok,t99666_ok,t99667_ok]
  decide +kernel
def t61441 : CertTree := (.advance 1 3 t99663)
theorem t61441_ok : checkTreeNode 11 72 9 [5,1,8,0,7,4,0,2,0,3] [] [] t61441 = true := by
  dsimp only [t61441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99663_ok]
  decide +kernel
def t61440 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61440_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,0,2,0,3] [8] [] t61440 = true := by
  decide +kernel
def t61439 : CertTree := (.branch false t99659 [(2,t99660),(4,t99661),(6,t99662)])
theorem t61439_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,0,2,8,3] [] [] t61439 = true := by
  dsimp only [t61439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99659_ok,t99660_ok,t99661_ok,t99662_ok]
  decide +kernel
def t61438 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61438_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,8,2,0,3] [] [] t61438 = true := by
  decide +kernel
def t61437 : CertTree := (.branch false t99655 [(2,t99656),(6,t99657),(8,t99658)])
theorem t61437_ok : checkTreeNode 11 72 9 [5,1,0,7,8,4,0,2,0,3] [] [] t61437 = true := by
  dsimp only [t61437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99655_ok,t99656_ok,t99657_ok,t99658_ok]
  decide +kernel
def t61436 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61436_ok : checkTreeNode 11 72 9 [5,1,8,7,0,4,0,2,0,3] [] [] t61436 = true := by
  decide +kernel
def t61435 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61435_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,0,2,0,3] [8] [] t61435 = true := by
  decide +kernel
def t61434 : CertTree := (.branch false t99650 [(3,t99651),(4,t99652),(6,t99653),(8,t99654)])
theorem t61434_ok : checkTreeNode 11 72 9 [5,1,7,0,0,4,0,2,0,3] [] [] t61434 = true := by
  dsimp only [t61434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99650_ok,t99651_ok,t99652_ok,t99653_ok,t99654_ok]
  decide +kernel
def t31349 : CertTree := (.branch false t61455 [(2,t61456),(3,t61457),(6,t61458),(8,t61459)])
theorem t31349_ok : checkTreeNode 11 72 8 [6,1,0,0,5,4,0,2,0,3] [] [] t31349 = true := by
  dsimp only [t31349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61455_ok,t61456_ok,t61457_ok,t61458_ok,t61459_ok]
  decide +kernel
def t31348 : CertTree := (.branch false t61450 [(2,t61451),(4,t61452),(6,t61453),(8,t61454)])
theorem t31348_ok : checkTreeNode 11 72 8 [6,1,0,5,0,4,0,2,0,3] [] [] t31348 = true := by
  dsimp only [t31348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61450_ok,t61451_ok,t61452_ok,t61453_ok,t61454_ok]
  decide +kernel
def t31347 : CertTree := (.branch false t61445 [(2,t61446),(3,t61447),(4,t61448),(6,t61449)])
theorem t31347_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,0,2,7,3] [] [] t31347 = true := by
  dsimp only [t31347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61445_ok,t61446_ok,t61447_ok,t61448_ok,t61449_ok]
  decide +kernel
def t31346 : CertTree := (.dual 10002 [(833,p 0xa94940a49c4a4c44d24418820c2),(834,p 0x54a4a04a4e44d24418820c2)] [])
theorem t31346_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,7,2,0,3] [] [] t31346 = true := by
  decide +kernel
def t31345 : CertTree := (.branch false t61440 [(2,t61441),(3,t61442),(6,t61443),(8,t61444)])
theorem t31345_ok : checkTreeNode 11 72 8 [5,1,0,0,7,4,0,2,0,3] [] [] t31345 = true := by
  dsimp only [t31345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61440_ok,t61441_ok,t61442_ok,t61443_ok,t61444_ok]
  decide +kernel
def t31344 : CertTree := (.branch false t61435 [(2,t61436),(4,t61437),(6,t61438),(8,t61439)])
theorem t31344_ok : checkTreeNode 11 72 8 [5,1,0,7,0,4,0,2,0,3] [] [] t31344 = true := by
  dsimp only [t31344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61435_ok,t61436_ok,t61437_ok,t61438_ok,t61439_ok]
  decide +kernel
def t31343 : CertTree := (.advance 1 3 t61434)
theorem t31343_ok : checkTreeNode 11 72 8 [5,1,7,0,0,4,0,2,0,3] [] [] t31343 = true := by
  dsimp only [t31343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61434_ok]
  decide +kernel
def t31342 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31342_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,0,2,0,3] [7] [] t31342 = true := by
  decide +kernel
def t13178 : CertTree := (.conflictDup 4 6 8 10)
theorem t13178_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,0,2,6,3] [] [] t13178 = true := by
  decide +kernel
def t13177 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13177_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,6,2,0,3] [] [] t13177 = true := by
  decide +kernel
def t13176 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13176_ok : checkTreeNode 11 72 7 [0,1,0,6,5,4,0,2,0,3] [] [] t13176 = true := by
  decide +kernel
def t13175 : CertTree := (.dual 9999 [(833,p 0xa94941524e610728d18830c410b),(834,p 0xa9494111ce6084207),(277,p 0xa929405),(2778,p 0x3)] [])
theorem t13175_ok : checkTreeNode 11 72 7 [0,1,6,0,5,4,0,2,0,3] [] [] t13175 = true := by
  decide +kernel
def t13174 : CertTree := (.advance 0 2 t31349)
theorem t13174_ok : checkTreeNode 11 72 7 [6,1,0,0,5,4,0,2,0,3] [] [] t13174 = true := by
  dsimp only [t13174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31349_ok]
  decide +kernel
def t13173 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13173_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,0,2,0,3] [6] [] t13173 = true := by
  decide +kernel
def t13172 : CertTree := (.dual 5 [(1,p 0x2641cc3462904883107),(1,p 0xa5285)] [])
theorem t13172_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,0,2,6,3] [] [] t13172 = true := by
  decide +kernel
def t13171 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13171_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,6,2,0,3] [] [] t13171 = true := by
  decide +kernel
def t13170 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13170_ok : checkTreeNode 11 72 7 [0,1,0,5,6,4,0,2,0,3] [] [] t13170 = true := by
  decide +kernel
def t13169 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13169_ok : checkTreeNode 11 72 7 [0,1,6,5,0,4,0,2,0,3] [] [] t13169 = true := by
  decide +kernel
def t13168 : CertTree := (.advance 0 2 t31348)
theorem t13168_ok : checkTreeNode 11 72 7 [6,1,0,5,0,4,0,2,0,3] [] [] t13168 = true := by
  dsimp only [t13168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31348_ok]
  decide +kernel
def t13167 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13167_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,0,2,0,3] [6] [] t13167 = true := by
  decide +kernel
def t13166 : CertTree := (.branch false t31342 [(2,t31343),(3,t31344),(4,t31345),(6,t31346),(8,t31347)])
theorem t13166_ok : checkTreeNode 11 72 7 [5,1,0,0,0,4,0,2,0,3] [] [] t13166 = true := by
  dsimp only [t13166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31342_ok,t31343_ok,t31344_ok,t31345_ok,t31346_ok,t31347_ok]
  decide +kernel
def t4243 : CertTree := (.dual 10002 [(1429,p 0x4c939869a4883107),(1428,p 0x739c6923863105),(714,p 0x6884205),(715,p 0x84205)] [])
theorem t4243_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,0,2,5,3] [] [] t4243 = true := by
  decide +kernel
def t4242 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4242_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,5,2,0,3] [] [] t4242 = true := by
  decide +kernel
def t4241 : CertTree := (.branch false t13173 [(0,t13174),(2,t13175),(3,t13176),(6,t13177),(8,t13178)])
theorem t4241_ok : checkTreeNode 11 72 6 [0,1,0,0,5,4,0,2,0,3] [] [] t4241 = true := by
  dsimp only [t4241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13173_ok,t13174_ok,t13175_ok,t13176_ok,t13177_ok,t13178_ok]
  decide +kernel
def t4240 : CertTree := (.branch false t13167 [(0,t13168),(2,t13169),(4,t13170),(6,t13171),(8,t13172)])
theorem t4240_ok : checkTreeNode 11 72 6 [0,1,0,5,0,4,0,2,0,3] [] [] t4240 = true := by
  dsimp only [t4240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13167_ok,t13168_ok,t13169_ok,t13170_ok,t13171_ok,t13172_ok]
  decide +kernel
def t4239 : CertTree := (.dual 50 [(1,p 0x1529282a51cc44d18830c4109),(10,p 0x1529282241cc34b1083084107),(2,p 0x25290c5285),(6,p 0xa5285)] [])
theorem t4239_ok : checkTreeNode 11 72 6 [0,1,5,0,0,4,0,2,0,3] [] [] t4239 = true := by
  decide +kernel
def t4238 : CertTree := (.advance 0 2 t13166)
theorem t4238_ok : checkTreeNode 11 72 6 [5,1,0,0,0,4,0,2,0,3] [] [] t4238 = true := by
  dsimp only [t4238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13166_ok]
  decide +kernel
def t4237 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4237_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,0,2,0,3] [5] [] t4237 = true := by
  decide +kernel
def t1046 : CertTree := (.dual 30 [(1,p 0xa94a49555544729068a310b),(2,p 0xa94a4955513c62905883109),(2,p 0xa94a4953cf3452903863107),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1046_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,0,2,0] [4] [] t1046 = true := by
  decide +kernel
def t1044 : CertTree := (.dual 9 [(1,p 0xaa269a4883107),(1,p 0x89a6963863105),(1,p 0x79a5923863105),(1,p 0x1a5884205)] [])
theorem t1044_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,2,4,3] [] [] t1044 = true := by
  decide +kernel
def t1043 : CertTree := (.dual 25 [(1,p 0x2a525029272689e58a3109),(1,p 0x2a52502927228964883109),(1,p 0x2a52502927227964883109),(1,p 0x2a52502927227964883107),(2,p 0x5884205),(1,p 0xa5285),(2,p 0x5)] [])
theorem t1043_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,4,2,0,3] [] [] t1043 = true := by
  decide +kernel
def t1042 : CertTree := (.branch false t4237 [(0,t4238),(2,t4239),(3,t4240),(4,t4241),(6,t4242),(8,t4243)])
theorem t1042_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,0,2,0,3] [] [] t1042 = true := by
  dsimp only [t1042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4237_ok,t4238_ok,t4239_ok,t4240_ok,t4241_ok,t4242_ok,t4243_ok]
  decide +kernel
end Pure11L72
