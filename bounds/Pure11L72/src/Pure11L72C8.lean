import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227622 : CertTree := (.conflictDup 2 5 5 9)
theorem t227622_ok : checkTreeNode 11 72 16 [4,1,7,14,9,2,15,3,10,6] [] [] t227622 = true := by
  decide +kernel
def t227621 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227621_ok : checkTreeNode 11 72 16 [4,1,7,14,9,2,0,3,10,6] [15] [] t227621 = true := by
  decide +kernel
def t224175 : CertTree := (.conflictDup 5 7 8 10)
theorem t224175_ok : checkTreeNode 11 72 15 [4,1,7,0,9,2,14,3,10,6] [] [] t224175 = true := by
  decide +kernel
def t224174 : CertTree := (.branch false t227621 [(6,t227622)])
theorem t224174_ok : checkTreeNode 11 72 15 [4,1,7,14,9,2,0,3,10,6] [] [] t224174 = true := by
  dsimp only [t224174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227621_ok,t227622_ok]
  decide +kernel
def t224173 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224173_ok : checkTreeNode 11 72 15 [4,1,7,0,9,2,0,3,10,6] [14] [] t224173 = true := by
  decide +kernel
def t216095 : CertTree := (.conflictDup 5 7 7 10)
theorem t216095_ok : checkTreeNode 11 72 14 [5,1,0,10,7,2,13,3,8,4] [] [] t216095 = true := by
  decide +kernel
def t216094 : CertTree := (.conflictDup 0 3 3 6)
theorem t216094_ok : checkTreeNode 11 72 14 [5,1,13,10,7,2,0,3,8,4] [] [] t216094 = true := by
  decide +kernel
def t216093 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216093_ok : checkTreeNode 11 72 14 [5,1,0,10,7,2,0,3,8,4] [13] [] t216093 = true := by
  decide +kernel
def t216092 : CertTree := (.branch false t224173 [(3,t224174),(6,t224175)])
theorem t216092_ok : checkTreeNode 11 72 14 [4,1,7,0,9,2,0,3,10,6] [] [] t216092 = true := by
  dsimp only [t216092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224173_ok,t224174_ok,t224175_ok]
  decide +kernel
def t199583 : CertTree := (.branch false t216093 [(2,t216094),(6,t216095)])
theorem t199583_ok : checkTreeNode 11 72 13 [5,1,0,10,7,2,0,3,8,4] [] [] t199583 = true := by
  dsimp only [t199583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216093_ok,t216094_ok,t216095_ok]
  decide +kernel
def t199582 : CertTree := (.conflictDup 3 5 5 8)
theorem t199582_ok : checkTreeNode 11 72 13 [4,1,0,8,9,2,12,3,7,6] [] [] t199582 = true := by
  decide +kernel
def t199581 : CertTree := (.conflictDup 1 3 8 10)
theorem t199581_ok : checkTreeNode 11 72 13 [4,1,12,8,9,2,0,3,7,6] [] [] t199581 = true := by
  decide +kernel
def t199580 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199580_ok : checkTreeNode 11 72 13 [4,1,0,8,9,2,0,3,7,6] [12] [] t199580 = true := by
  decide +kernel
def t199579 : CertTree := (.advance 7 9 t216092)
theorem t199579_ok : checkTreeNode 11 72 13 [4,1,7,0,9,2,0,3,10,6] [] [] t199579 = true := by
  dsimp only [t199579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216092_ok]
  decide +kernel
def t199578 : CertTree := (.conflictDup 3 6 6 9)
theorem t199578_ok : checkTreeNode 11 72 13 [4,1,0,11,8,2,12,3,6,7] [] [] t199578 = true := by
  decide +kernel
def t199577 : CertTree := (.conflictDup 1 3 8 10)
theorem t199577_ok : checkTreeNode 11 72 13 [4,1,12,11,8,2,0,3,6,7] [] [] t199577 = true := by
  decide +kernel
def t199576 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199576_ok : checkTreeNode 11 72 13 [4,1,0,11,8,2,0,3,6,7] [12] [] t199576 = true := by
  decide +kernel
def t172355 : CertTree := (.conflictDup 5 7 7 10)
theorem t172355_ok : checkTreeNode 11 72 12 [7,1,0,5,0,2,11,3,6,4] [] [] t172355 = true := by
  decide +kernel
def t172354 : CertTree := (.conflictDup 4 6 7 10)
theorem t172354_ok : checkTreeNode 11 72 12 [7,1,0,5,11,2,0,3,6,4] [] [] t172354 = true := by
  decide +kernel
def t172353 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t172353_ok : checkTreeNode 11 72 12 [7,1,11,5,0,2,0,3,6,4] [] [] t172353 = true := by
  decide +kernel
def t172352 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172352_ok : checkTreeNode 11 72 12 [7,1,0,5,0,2,0,3,6,4] [11] [] t172352 = true := by
  decide +kernel
def t172351 : CertTree := (.advance 8 10 t199583)
theorem t172351_ok : checkTreeNode 11 72 12 [5,1,0,10,7,2,0,3,8,4] [] [] t172351 = true := by
  dsimp only [t172351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199583_ok]
  decide +kernel
def t172350 : CertTree := (.conflictDup 5 7 8 10)
theorem t172350_ok : checkTreeNode 11 72 12 [5,1,0,7,8,2,11,3,9,4] [] [] t172350 = true := by
  decide +kernel
def t172349 : CertTree := (.conflictDup 1 3 7 9)
theorem t172349_ok : checkTreeNode 11 72 12 [5,1,11,7,8,2,0,3,9,4] [] [] t172349 = true := by
  decide +kernel
def t172348 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172348_ok : checkTreeNode 11 72 12 [5,1,0,7,8,2,0,3,9,4] [11] [] t172348 = true := by
  decide +kernel
def t172347 : CertTree := (.branch false t199580 [(2,t199581),(6,t199582)])
theorem t172347_ok : checkTreeNode 11 72 12 [4,1,0,8,9,2,0,3,7,6] [] [] t172347 = true := by
  dsimp only [t172347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199580_ok,t199581_ok,t199582_ok]
  decide +kernel
def t172346 : CertTree := (.advance 0 3 t199579)
theorem t172346_ok : checkTreeNode 11 72 12 [4,1,7,0,9,2,0,3,10,6] [] [] t172346 = true := by
  dsimp only [t172346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199579_ok]
  decide +kernel
def t172345 : CertTree := (.conflictDup 5 7 8 10)
theorem t172345_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,11,3,6,7] [] [] t172345 = true := by
  decide +kernel
def t172344 : CertTree := (.branch false t199576 [(2,t199577),(6,t199578)])
theorem t172344_ok : checkTreeNode 11 72 12 [4,1,0,11,8,2,0,3,6,7] [] [] t172344 = true := by
  dsimp only [t172344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199576_ok,t199577_ok,t199578_ok]
  decide +kernel
def t172343 : CertTree := (.conflictDup 0 3 7 10)
theorem t172343_ok : checkTreeNode 11 72 12 [4,1,11,0,8,2,0,3,6,7] [] [] t172343 = true := by
  decide +kernel
def t172342 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172342_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,0,3,6,7] [11] [] t172342 = true := by
  decide +kernel
def t172341 : CertTree := (.conflictDup 5 7 8 10)
theorem t172341_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,11,3,6,7] [] [] t172341 = true := by
  decide +kernel
def t172340 : CertTree := (.conflictDup 0 3 7 10)
theorem t172340_ok : checkTreeNode 11 72 12 [4,1,11,8,10,2,0,3,6,7] [] [] t172340 = true := by
  decide +kernel
def t172339 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172339_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,0,3,6,7] [11] [] t172339 = true := by
  decide +kernel
def t137250 : CertTree := (.branch false t172352 [(2,t172353),(4,t172354),(6,t172355)])
theorem t137250_ok : checkTreeNode 11 72 11 [7,1,0,5,0,2,0,3,6,4] [] [] t137250 = true := by
  dsimp only [t137250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172352_ok,t172353_ok,t172354_ok,t172355_ok]
  decide +kernel
def t137249 : CertTree := (.conflictDup 5 7 8 10)
theorem t137249_ok : checkTreeNode 11 72 11 [5,1,0,0,7,2,10,3,8,4] [] [] t137249 = true := by
  decide +kernel
def t137248 : CertTree := (.advance 7 9 t172351)
theorem t137248_ok : checkTreeNode 11 72 11 [5,1,0,10,7,2,0,3,8,4] [] [] t137248 = true := by
  dsimp only [t137248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172351_ok]
  decide +kernel
def t137247 : CertTree := (.conflictDup 1 3 7 9)
theorem t137247_ok : checkTreeNode 11 72 11 [5,1,10,0,7,2,0,3,8,4] [] [] t137247 = true := by
  decide +kernel
def t137246 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137246_ok : checkTreeNode 11 72 11 [5,1,0,0,7,2,0,3,8,4] [10] [] t137246 = true := by
  decide +kernel
def t137245 : CertTree := (.conflictDup 3 6 7 10)
theorem t137245_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,0,3,10,4] [] [] t137245 = true := by
  decide +kernel
def t137244 : CertTree := (.conflictDup 3 5 5 8)
theorem t137244_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,10,3,0,4] [] [] t137244 = true := by
  decide +kernel
def t137243 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t137243_ok : checkTreeNode 11 72 11 [5,1,10,8,7,2,0,3,0,4] [] [] t137243 = true := by
  decide +kernel
def t137242 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137242_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,0,3,0,4] [10] [] t137242 = true := by
  decide +kernel
def t137241 : CertTree := (.branch false t172348 [(2,t172349),(6,t172350)])
theorem t137241_ok : checkTreeNode 11 72 11 [5,1,0,7,8,2,0,3,9,4] [] [] t137241 = true := by
  dsimp only [t137241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172348_ok,t172349_ok,t172350_ok]
  decide +kernel
def t137240 : CertTree := (.conflictDup 0 3 7 9)
theorem t137240_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,0,3,10,4] [] [] t137240 = true := by
  decide +kernel
def t137239 : CertTree := (.conflictDup 0 3 6 8)
theorem t137239_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,10,3,0,4] [] [] t137239 = true := by
  decide +kernel
def t137238 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t137238_ok : checkTreeNode 11 72 11 [5,1,7,10,9,2,0,3,0,4] [] [] t137238 = true := by
  decide +kernel
def t137237 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t137237_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,0,3,0,4] [10] [] t137237 = true := by
  decide +kernel
def t137236 : CertTree := (.advance 4 6 t172347)
theorem t137236_ok : checkTreeNode 11 72 11 [4,1,0,8,9,2,0,3,7,6] [] [] t137236 = true := by
  dsimp only [t137236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172347_ok]
  decide +kernel
def t137235 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t137235_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,10,3,8,6] [] [] t137235 = true := by
  decide +kernel
def t137234 : CertTree := (.conflictDup 3 5 7 10)
theorem t137234_ok : checkTreeNode 11 72 11 [4,1,0,10,7,2,0,3,8,6] [] [] t137234 = true := by
  decide +kernel
def t137233 : CertTree := (.conflictDup 1 3 7 9)
theorem t137233_ok : checkTreeNode 11 72 11 [4,1,10,0,7,2,0,3,8,6] [] [] t137233 = true := by
  decide +kernel
def t137232 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137232_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,0,3,8,6] [10] [] t137232 = true := by
  decide +kernel
def t137231 : CertTree := (.advance 4 6 t172346)
theorem t137231_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,0,3,10,6] [] [] t137231 = true := by
  dsimp only [t137231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172346_ok]
  decide +kernel
def t137230 : CertTree := (.conflictDup 0 3 5 7)
theorem t137230_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,10,3,0,6] [] [] t137230 = true := by
  decide +kernel
def t137229 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t137229_ok : checkTreeNode 11 72 11 [4,1,7,10,9,2,0,3,0,6] [] [] t137229 = true := by
  decide +kernel
def t137228 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t137228_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,0,3,0,6] [10] [] t137228 = true := by
  decide +kernel
def t137227 : CertTree := (.branch false t172342 [(2,t172343),(3,t172344),(6,t172345)])
theorem t137227_ok : checkTreeNode 11 72 11 [4,1,0,0,8,2,0,3,6,7] [] [] t137227 = true := by
  dsimp only [t137227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172342_ok,t172343_ok,t172344_ok,t172345_ok]
  decide +kernel
def t137226 : CertTree := (.conflictDup 6 8 8 10)
theorem t137226_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,10,3,6,7] [] [] t137226 = true := by
  decide +kernel
def t137225 : CertTree := (.branch false t172339 [(2,t172340),(6,t172341)])
theorem t137225_ok : checkTreeNode 11 72 11 [4,1,0,8,10,2,0,3,6,7] [] [] t137225 = true := by
  dsimp only [t137225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172339_ok,t172340_ok,t172341_ok]
  decide +kernel
def t137224 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t137224_ok : checkTreeNode 11 72 11 [4,1,10,8,0,2,0,3,6,7] [] [] t137224 = true := by
  decide +kernel
def t137223 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137223_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,0,3,6,7] [10] [] t137223 = true := by
  decide +kernel
def t98405 : CertTree := (.advance 8 10 t137250)
theorem t98405_ok : checkTreeNode 11 72 10 [7,1,0,5,0,2,0,3,6,4] [] [] t98405 = true := by
  dsimp only [t98405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137250_ok]
  decide +kernel
def t98404 : CertTree := (.conflictDup 6 8 8 10)
theorem t98404_ok : checkTreeNode 11 72 10 [6,1,0,5,0,2,9,3,8,4] [] [] t98404 = true := by
  decide +kernel
def t98403 : CertTree := (.conflictDup 4 6 7 9)
theorem t98403_ok : checkTreeNode 11 72 10 [6,1,0,5,9,2,0,3,8,4] [] [] t98403 = true := by
  decide +kernel
def t98402 : CertTree := (.conflictDup 1 4 7 10)
theorem t98402_ok : checkTreeNode 11 72 10 [6,1,9,5,0,2,0,3,8,4] [] [] t98402 = true := by
  decide +kernel
def t98401 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98401_ok : checkTreeNode 11 72 10 [6,1,0,5,0,2,0,3,8,4] [9] [] t98401 = true := by
  decide +kernel
def t98400 : CertTree := (.conflictDup 5 7 8 10)
theorem t98400_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,9,3,7,4] [] [] t98400 = true := by
  decide +kernel
def t98399 : CertTree := (.conflictDup 4 6 8 10)
theorem t98399_ok : checkTreeNode 11 72 10 [5,1,0,8,9,2,0,3,7,4] [] [] t98399 = true := by
  decide +kernel
def t98398 : CertTree := (.conflictDup 1 3 7 9)
theorem t98398_ok : checkTreeNode 11 72 10 [5,1,9,8,0,2,0,3,7,4] [] [] t98398 = true := by
  decide +kernel
def t98397 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98397_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,3,7,4] [9] [] t98397 = true := by
  decide +kernel
def t98396 : CertTree := (.branch false t137246 [(2,t137247),(3,t137248),(6,t137249)])
theorem t98396_ok : checkTreeNode 11 72 10 [5,1,0,0,7,2,0,3,8,4] [] [] t98396 = true := by
  dsimp only [t98396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137246_ok,t137247_ok,t137248_ok,t137249_ok]
  decide +kernel
def t98395 : CertTree := (.branch false t137242 [(2,t137243),(6,t137244),(8,t137245)])
theorem t98395_ok : checkTreeNode 11 72 10 [5,1,0,8,7,2,0,3,0,4] [] [] t98395 = true := by
  dsimp only [t98395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137242_ok,t137243_ok,t137244_ok,t137245_ok]
  decide +kernel
def t98394 : CertTree := (.conflictDup 6 8 8 10)
theorem t98394_ok : checkTreeNode 11 72 10 [5,1,0,7,0,2,9,3,8,4] [] [] t98394 = true := by
  decide +kernel
def t98393 : CertTree := (.conflictDup 4 6 7 9)
theorem t98393_ok : checkTreeNode 11 72 10 [5,1,0,7,9,2,0,3,8,4] [] [] t98393 = true := by
  decide +kernel
def t98392 : CertTree := (.conflictDup 0 3 7 10)
theorem t98392_ok : checkTreeNode 11 72 10 [5,1,9,7,0,2,0,3,8,4] [] [] t98392 = true := by
  decide +kernel
def t98391 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98391_ok : checkTreeNode 11 72 10 [5,1,0,7,0,2,0,3,8,4] [9] [] t98391 = true := by
  decide +kernel
def t98390 : CertTree := (.advance 4 6 t137241)
theorem t98390_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,0,3,9,4] [] [] t98390 = true := by
  dsimp only [t98390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137241_ok]
  decide +kernel
def t98389 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t98389_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,9,3,0,4] [] [] t98389 = true := by
  decide +kernel
def t98388 : CertTree := (.conflictDup 1 3 4 6)
theorem t98388_ok : checkTreeNode 11 72 10 [5,1,9,7,8,2,0,3,0,4] [] [] t98388 = true := by
  decide +kernel
def t98387 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98387_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,0,3,0,4] [9] [] t98387 = true := by
  decide +kernel
def t98386 : CertTree := (.conflictDup 0 3 8 10)
theorem t98386_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,0,3,9,4] [] [] t98386 = true := by
  decide +kernel
def t98385 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t98385_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,9,3,0,4] [] [] t98385 = true := by
  decide +kernel
def t98384 : CertTree := (.branch false t137237 [(3,t137238),(6,t137239),(8,t137240)])
theorem t98384_ok : checkTreeNode 11 72 10 [5,1,7,0,9,2,0,3,0,4] [] [] t98384 = true := by
  dsimp only [t98384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137237_ok,t137238_ok,t137239_ok,t137240_ok]
  decide +kernel
def t98383 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t98383_ok : checkTreeNode 11 72 10 [5,1,7,9,0,2,0,3,0,4] [] [] t98383 = true := by
  decide +kernel
def t98382 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98382_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,0,3,0,4] [9] [] t98382 = true := by
  decide +kernel
def t98381 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t98381_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,9,3,7,6] [] [] t98381 = true := by
  decide +kernel
def t98380 : CertTree := (.advance 7 9 t137236)
theorem t98380_ok : checkTreeNode 11 72 10 [4,1,0,8,9,2,0,3,7,6] [] [] t98380 = true := by
  dsimp only [t98380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137236_ok]
  decide +kernel
def t98379 : CertTree := (.conflictDup 1 3 7 9)
theorem t98379_ok : checkTreeNode 11 72 10 [4,1,9,8,0,2,0,3,7,6] [] [] t98379 = true := by
  decide +kernel
def t98378 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98378_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,3,7,6] [9] [] t98378 = true := by
  decide +kernel
def t98377 : CertTree := (.branch false t137232 [(2,t137233),(3,t137234),(6,t137235)])
theorem t98377_ok : checkTreeNode 11 72 10 [4,1,0,0,7,2,0,3,8,6] [] [] t98377 = true := by
  dsimp only [t98377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137232_ok,t137233_ok,t137234_ok,t137235_ok]
  decide +kernel
def t98376 : CertTree := (.conflictDup 5 8 8 10)
theorem t98376_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,9,3,8,6] [] [] t98376 = true := by
  decide +kernel
def t98375 : CertTree := (.conflictDup 4 6 7 9)
theorem t98375_ok : checkTreeNode 11 72 10 [4,1,0,7,9,2,0,3,8,6] [] [] t98375 = true := by
  decide +kernel
def t98374 : CertTree := (.conflictDup 0 3 8 10)
theorem t98374_ok : checkTreeNode 11 72 10 [4,1,9,7,0,2,0,3,8,6] [] [] t98374 = true := by
  decide +kernel
def t98373 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98373_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,0,3,8,6] [9] [] t98373 = true := by
  decide +kernel
def t98372 : CertTree := (.conflictDup 0 3 7 9)
theorem t98372_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,0,3,9,6] [] [] t98372 = true := by
  decide +kernel
def t98371 : CertTree := (.conflictDup 0 3 6 8)
theorem t98371_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,9,3,0,6] [] [] t98371 = true := by
  decide +kernel
def t98370 : CertTree := (.branch false t137228 [(3,t137229),(6,t137230),(8,t137231)])
theorem t98370_ok : checkTreeNode 11 72 10 [4,1,7,0,9,2,0,3,0,6] [] [] t98370 = true := by
  dsimp only [t98370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137228_ok,t137229_ok,t137230_ok,t137231_ok]
  decide +kernel
def t98369 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t98369_ok : checkTreeNode 11 72 10 [4,1,7,9,0,2,0,3,0,6] [] [] t98369 = true := by
  decide +kernel
def t98368 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98368_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,0,3,0,6] [9] [] t98368 = true := by
  decide +kernel
def t98367 : CertTree := (.advance 4 6 t137227)
theorem t98367_ok : checkTreeNode 11 72 10 [4,1,0,0,8,2,0,3,6,7] [] [] t98367 = true := by
  dsimp only [t98367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137227_ok]
  decide +kernel
def t98366 : CertTree := (.branch false t137223 [(2,t137224),(4,t137225),(6,t137226)])
theorem t98366_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,3,6,7] [] [] t98366 = true := by
  dsimp only [t98366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137223_ok,t137224_ok,t137225_ok,t137226_ok]
  decide +kernel
def t60458 : CertTree := (.advance 7 9 t98405)
theorem t60458_ok : checkTreeNode 11 72 9 [7,1,0,5,0,2,0,3,6,4] [] [] t60458 = true := by
  dsimp only [t60458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98405_ok]
  decide +kernel
def t60457 : CertTree := (.branch false t98401 [(2,t98402),(4,t98403),(6,t98404)])
theorem t60457_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,0,3,8,4] [] [] t60457 = true := by
  dsimp only [t60457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98401_ok,t98402_ok,t98403_ok,t98404_ok]
  decide +kernel
def t60456 : CertTree := (.dual 9999 [(1111,p 0x54a4a04a4e252622394824418820c2),(370,p 0x54a4a04a4e25261e294824418820c2),(371,p 0x5494a0314a1c318818c2)] [])
theorem t60456_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,8,3,0,4] [] [] t60456 = true := by
  decide +kernel
def t60455 : CertTree := (.dual 17 [(1,p 0x54a4a0a94730939441c834618830c2),(1,p 0x1529282241cc24418818c2)] [])
theorem t60455_ok : checkTreeNode 11 72 9 [6,1,0,5,8,2,0,3,0,4] [] [] t60455 = true := by
  decide +kernel
def t60454 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60454_ok : checkTreeNode 11 72 9 [6,1,8,5,0,2,0,3,0,4] [] [] t60454 = true := by
  decide +kernel
def t60453 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60453_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,0,3,0,4] [8] [] t60453 = true := by
  decide +kernel
def t60452 : CertTree := (.conflictDup 6 8 8 10)
theorem t60452_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,8,3,7,4] [] [] t60452 = true := by
  decide +kernel
def t60451 : CertTree := (.conflictDup 4 6 7 9)
theorem t60451_ok : checkTreeNode 11 72 9 [5,1,0,0,8,2,0,3,7,4] [] [] t60451 = true := by
  decide +kernel
def t60450 : CertTree := (.branch false t98397 [(2,t98398),(4,t98399),(6,t98400)])
theorem t60450_ok : checkTreeNode 11 72 9 [5,1,0,8,0,2,0,3,7,4] [] [] t60450 = true := by
  dsimp only [t60450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98397_ok,t98398_ok,t98399_ok,t98400_ok]
  decide +kernel
def t60449 : CertTree := (.conflictDup 0 3 7 10)
theorem t60449_ok : checkTreeNode 11 72 9 [5,1,8,0,0,2,0,3,7,4] [] [] t60449 = true := by
  decide +kernel
def t60448 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60448_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,3,7,4] [8] [] t60448 = true := by
  decide +kernel
def t60447 : CertTree := (.advance 4 6 t98396)
theorem t60447_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,0,3,8,4] [] [] t60447 = true := by
  dsimp only [t60447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98396_ok]
  decide +kernel
def t60446 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60446_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,8,3,0,4] [] [] t60446 = true := by
  decide +kernel
def t60445 : CertTree := (.advance 4 6 t98395)
theorem t60445_ok : checkTreeNode 11 72 9 [5,1,0,8,7,2,0,3,0,4] [] [] t60445 = true := by
  dsimp only [t60445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98395_ok]
  decide +kernel
def t60444 : CertTree := (.conflictDup 1 3 4 6)
theorem t60444_ok : checkTreeNode 11 72 9 [5,1,8,0,7,2,0,3,0,4] [] [] t60444 = true := by
  decide +kernel
def t60443 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60443_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,0,3,0,4] [8] [] t60443 = true := by
  decide +kernel
def t60442 : CertTree := (.branch false t98391 [(2,t98392),(4,t98393),(6,t98394)])
theorem t60442_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,0,3,8,4] [] [] t60442 = true := by
  dsimp only [t60442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98391_ok,t98392_ok,t98393_ok,t98394_ok]
  decide +kernel
def t60441 : CertTree := (.dual 9999 [(1111,p 0x54a4a04a4e252622394824418820c2),(370,p 0x54a4a04a4e25261e294824418820c2),(371,p 0x5494a0314a1c318818c2)] [])
theorem t60441_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,8,3,0,4] [] [] t60441 = true := by
  decide +kernel
def t60440 : CertTree := (.branch false t98387 [(2,t98388),(6,t98389),(8,t98390)])
theorem t60440_ok : checkTreeNode 11 72 9 [5,1,0,7,8,2,0,3,0,4] [] [] t60440 = true := by
  dsimp only [t60440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98387_ok,t98388_ok,t98389_ok,t98390_ok]
  decide +kernel
def t60439 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60439_ok : checkTreeNode 11 72 9 [5,1,8,7,0,2,0,3,0,4] [] [] t60439 = true := by
  decide +kernel
def t60438 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60438_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,0,3,0,4] [8] [] t60438 = true := by
  decide +kernel
def t60437 : CertTree := (.branch false t98382 [(3,t98383),(4,t98384),(6,t98385),(8,t98386)])
theorem t60437_ok : checkTreeNode 11 72 9 [5,1,7,0,0,2,0,3,0,4] [] [] t60437 = true := by
  dsimp only [t60437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98382_ok,t98383_ok,t98384_ok,t98385_ok,t98386_ok]
  decide +kernel
def t60436 : CertTree := (.conflictDup 5 8 8 10)
theorem t60436_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,3,7,6] [] [] t60436 = true := by
  decide +kernel
def t60435 : CertTree := (.conflictDup 4 6 7 9)
theorem t60435_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,3,7,6] [] [] t60435 = true := by
  decide +kernel
def t60434 : CertTree := (.branch false t98378 [(2,t98379),(4,t98380),(6,t98381)])
theorem t60434_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,3,7,6] [] [] t60434 = true := by
  dsimp only [t60434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98378_ok,t98379_ok,t98380_ok,t98381_ok]
  decide +kernel
def t60433 : CertTree := (.conflictDup 0 3 8 10)
theorem t60433_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,3,7,6] [] [] t60433 = true := by
  decide +kernel
def t60432 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60432_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,3,7,6] [8] [] t60432 = true := by
  decide +kernel
def t60431 : CertTree := (.advance 4 6 t98377)
theorem t60431_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,0,3,8,6] [] [] t60431 = true := by
  dsimp only [t60431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98377_ok]
  decide +kernel
def t60430 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60430_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,8,3,0,6] [] [] t60430 = true := by
  decide +kernel
def t60429 : CertTree := (.dual 17 [(1,p 0x54a4a0a94730939441c834618830c2),(1,p 0x1529282241cc24418818c2)] [])
theorem t60429_ok : checkTreeNode 11 72 9 [4,1,0,8,7,2,0,3,0,6] [] [] t60429 = true := by
  decide +kernel
def t60428 : CertTree := (.conflictDup 1 3 4 6)
theorem t60428_ok : checkTreeNode 11 72 9 [4,1,8,0,7,2,0,3,0,6] [] [] t60428 = true := by
  decide +kernel
def t60427 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60427_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,0,3,0,6] [8] [] t60427 = true := by
  decide +kernel
def t60426 : CertTree := (.branch false t98373 [(2,t98374),(4,t98375),(6,t98376)])
theorem t60426_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,3,8,6] [] [] t60426 = true := by
  dsimp only [t60426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98373_ok,t98374_ok,t98375_ok,t98376_ok]
  decide +kernel
def t60425 : CertTree := (.dual 9999 [(1111,p 0x54a4a04a4e252622394824418820c2),(370,p 0x54a4a04a4e25261e294824418820c2),(371,p 0x5494a0314a1c318818c2)] [])
theorem t60425_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,8,3,0,6] [] [] t60425 = true := by
  decide +kernel
def t60424 : CertTree := (.dual 17 [(1,p 0x54a4a0a94730939441c834618830c2),(1,p 0x1529282241cc24418818c2)] [])
theorem t60424_ok : checkTreeNode 11 72 9 [4,1,0,7,8,2,0,3,0,6] [] [] t60424 = true := by
  decide +kernel
def t60423 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60423_ok : checkTreeNode 11 72 9 [4,1,8,7,0,2,0,3,0,6] [] [] t60423 = true := by
  decide +kernel
def t60422 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60422_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,3,0,6] [8] [] t60422 = true := by
  decide +kernel
def t60421 : CertTree := (.branch false t98368 [(3,t98369),(4,t98370),(6,t98371),(8,t98372)])
theorem t60421_ok : checkTreeNode 11 72 9 [4,1,7,0,0,2,0,3,0,6] [] [] t60421 = true := by
  dsimp only [t60421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98368_ok,t98369_ok,t98370_ok,t98371_ok,t98372_ok]
  decide +kernel
def t60420 : CertTree := (.conflictDup 5 8 8 10)
theorem t60420_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,3,6,7] [] [] t60420 = true := by
  decide +kernel
def t60419 : CertTree := (.advance 7 9 t98367)
theorem t60419_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,3,6,7] [] [] t60419 = true := by
  dsimp only [t60419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98367_ok]
  decide +kernel
def t60418 : CertTree := (.advance 7 9 t98366)
theorem t60418_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,3,6,7] [] [] t60418 = true := by
  dsimp only [t60418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98366_ok]
  decide +kernel
def t60417 : CertTree := (.conflictDup 0 3 8 10)
theorem t60417_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,3,6,7] [] [] t60417 = true := by
  decide +kernel
def t60416 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60416_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,3,6,7] [8] [] t60416 = true := by
  decide +kernel
def t30815 : CertTree := (.conflictDup 6 8 8 10)
theorem t30815_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,7,3,6,4] [] [] t30815 = true := by
  decide +kernel
def t30814 : CertTree := (.conflictDup 4 6 7 9)
theorem t30814_ok : checkTreeNode 11 72 8 [0,1,0,5,7,2,0,3,6,4] [] [] t30814 = true := by
  decide +kernel
def t30813 : CertTree := (.conflictDup 1 4 7 10)
theorem t30813_ok : checkTreeNode 11 72 8 [0,1,7,5,0,2,0,3,6,4] [] [] t30813 = true := by
  decide +kernel
def t30812 : CertTree := (.advance 0 2 t60458)
theorem t30812_ok : checkTreeNode 11 72 8 [7,1,0,5,0,2,0,3,6,4] [] [] t30812 = true := by
  dsimp only [t30812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60458_ok]
  decide +kernel
def t30811 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30811_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,0,3,6,4] [7] [] t30811 = true := by
  decide +kernel
def t30810 : CertTree := (.branch false t60453 [(2,t60454),(4,t60455),(6,t60456),(8,t60457)])
theorem t30810_ok : checkTreeNode 11 72 8 [6,1,0,5,0,2,0,3,0,4] [] [] t30810 = true := by
  dsimp only [t30810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60453_ok,t60454_ok,t60455_ok,t60456_ok,t60457_ok]
  decide +kernel
def t30809 : CertTree := (.branch false t60448 [(2,t60449),(3,t60450),(4,t60451),(6,t60452)])
theorem t30809_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,3,7,4] [] [] t30809 = true := by
  dsimp only [t30809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60448_ok,t60449_ok,t60450_ok,t60451_ok,t60452_ok]
  decide +kernel
def t30808 : CertTree := (.dual 5001 [(139,p 0xa94940a49c524c45134618830c2),(347,p 0xa94940a49c524c44d24418820c2),(139,p 0x54a4a04a4e3cd24418820c2),(139,p 0x2a4a503491c318818c2)] [])
theorem t30808_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,7,3,0,4] [] [] t30808 = true := by
  decide +kernel
def t30807 : CertTree := (.branch false t60443 [(2,t60444),(3,t60445),(6,t60446),(8,t60447)])
theorem t30807_ok : checkTreeNode 11 72 8 [5,1,0,0,7,2,0,3,0,4] [] [] t30807 = true := by
  dsimp only [t30807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60443_ok,t60444_ok,t60445_ok,t60446_ok,t60447_ok]
  decide +kernel
def t30806 : CertTree := (.branch false t60438 [(2,t60439),(4,t60440),(6,t60441),(8,t60442)])
theorem t30806_ok : checkTreeNode 11 72 8 [5,1,0,7,0,2,0,3,0,4] [] [] t30806 = true := by
  dsimp only [t30806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60438_ok,t60439_ok,t60440_ok,t60441_ok,t60442_ok]
  decide +kernel
def t30805 : CertTree := (.advance 1 3 t60437)
theorem t30805_ok : checkTreeNode 11 72 8 [5,1,7,0,0,2,0,3,0,4] [] [] t30805 = true := by
  dsimp only [t30805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60437_ok]
  decide +kernel
def t30804 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30804_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,3,0,4] [7] [] t30804 = true := by
  decide +kernel
def t30803 : CertTree := (.branch false t60432 [(2,t60433),(3,t60434),(4,t60435),(6,t60436)])
theorem t30803_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,3,7,6] [] [] t30803 = true := by
  dsimp only [t30803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60432_ok,t60433_ok,t60434_ok,t60435_ok,t60436_ok]
  decide +kernel
def t30802 : CertTree := (.dual 5001 [(139,p 0xa94940a49c524c45134618830c2),(347,p 0xa94940a49c524c44d24418820c2),(139,p 0x54a4a04a4e3cd24418820c2),(139,p 0x2a4a503491c318818c2)] [])
theorem t30802_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,3,0,6] [] [] t30802 = true := by
  decide +kernel
def t30801 : CertTree := (.branch false t60427 [(2,t60428),(3,t60429),(6,t60430),(8,t60431)])
theorem t30801_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,3,0,6] [] [] t30801 = true := by
  dsimp only [t30801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60427_ok,t60428_ok,t60429_ok,t60430_ok,t60431_ok]
  decide +kernel
def t30800 : CertTree := (.branch false t60422 [(2,t60423),(4,t60424),(6,t60425),(8,t60426)])
theorem t30800_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,3,0,6] [] [] t30800 = true := by
  dsimp only [t30800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60422_ok,t60423_ok,t60424_ok,t60425_ok,t60426_ok]
  decide +kernel
def t30799 : CertTree := (.advance 1 3 t60421)
theorem t30799_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,3,0,6] [] [] t30799 = true := by
  dsimp only [t30799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60421_ok]
  decide +kernel
def t30798 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30798_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,3,0,6] [7] [] t30798 = true := by
  decide +kernel
def t30797 : CertTree := (.branch false t60416 [(2,t60417),(3,t60418),(4,t60419),(6,t60420)])
theorem t30797_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,3,6,7] [] [] t30797 = true := by
  dsimp only [t30797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60416_ok,t60417_ok,t60418_ok,t60419_ok,t60420_ok]
  decide +kernel
def t30796 : CertTree := (.conflictDup 5 7 7 9)
theorem t30796_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,3,6,0] [] [] t30796 = true := by
  decide +kernel
def t30795 : CertTree := (.conflictDup 4 6 7 9)
theorem t30795_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,3,6,0] [] [] t30795 = true := by
  decide +kernel
def t30794 : CertTree := (.dual 10003 [(417,p 0x15294914a41528e626414834618830c2),(416,p 0x15294914a41324e61e314824418820c2),(417,p 0x15294914a41120e61a314824418820c2)] [])
theorem t30794_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,3,6,0] [] [] t30794 = true := by
  decide +kernel
def t30793 : CertTree := (.dual 16 [(1,p 0x15294914a41324e61e68c41862082102),(1,p 0xa94a48a520890730f24420c2104),(1,p 0xa94a48a52078e730d24420c2104),(1,p 0x2a52923c7398314a),(5,p 0x5294)] [])
theorem t30793_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,3,6,0] [] [] t30793 = true := by
  decide +kernel
def t30792 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t30792_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,3,6,0] [7] [] t30792 = true := by
  decide +kernel
def t12823 : CertTree := (.conflictDup 6 8 8 10)
theorem t12823_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,6,3,5,4] [] [] t12823 = true := by
  decide +kernel
def t12822 : CertTree := (.conflictDup 4 6 7 9)
theorem t12822_ok : checkTreeNode 11 72 7 [0,1,0,0,6,2,0,3,5,4] [] [] t12822 = true := by
  decide +kernel
def t12821 : CertTree := (.dual 10 [(1,p 0x2649cc3462904883107),(1,p 0x2241cc3462904883107),(1,p 0xc5285),(1,p 0x5)] [])
theorem t12821_ok : checkTreeNode 11 72 7 [0,1,0,6,0,2,0,3,5,4] [] [] t12821 = true := by
  decide +kernel
def t12820 : CertTree := (.dual 10002 [(395,p 0x2a51cc44d14830a4109),(789,p 0x2a41cc34b14830a4109),(132,p 0x2241cc3491083084107),(263,p 0x41ce3491083084107),(132,p 0x839c6884207),(1842,p 0xa5285)] [])
theorem t12820_ok : checkTreeNode 11 72 7 [0,1,6,0,0,2,0,3,5,4] [] [] t12820 = true := by
  decide +kernel
def t12819 : CertTree := (.dual 2 [(1,p 0xf1ce61a48e18c4),(1,p 0x2108)] [])
theorem t12819_ok : checkTreeNode 11 72 7 [6,1,0,0,0,2,0,3,5,4] [] [] t12819 = true := by
  decide +kernel
def t12818 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t12818_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,0,3,5,4] [6] [] t12818 = true := by
  decide +kernel
def t12817 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t12817_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,0,3,6,4] [] [] t12817 = true := by
  decide +kernel
def t12816 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12816_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,6,3,0,4] [] [] t12816 = true := by
  decide +kernel
def t12815 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t12815_ok : checkTreeNode 11 72 7 [0,1,0,6,5,2,0,3,0,4] [] [] t12815 = true := by
  decide +kernel
def t12814 : CertTree := (.conflictDup 1 3 4 6)
theorem t12814_ok : checkTreeNode 11 72 7 [0,1,6,0,5,2,0,3,0,4] [] [] t12814 = true := by
  decide +kernel
def t12813 : CertTree := (.conflictDup 0 2 4 6)
theorem t12813_ok : checkTreeNode 11 72 7 [6,1,0,0,5,2,0,3,0,4] [] [] t12813 = true := by
  decide +kernel
def t12812 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t12812_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,0,3,0,4] [6] [] t12812 = true := by
  decide +kernel
def t12811 : CertTree := (.branch false t30811 [(0,t30812),(2,t30813),(4,t30814),(6,t30815)])
theorem t12811_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,3,6,4] [] [] t12811 = true := by
  dsimp only [t12811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30811_ok,t30812_ok,t30813_ok,t30814_ok,t30815_ok]
  decide +kernel
def t12810 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44729068a310b),(2,p 0x54a4a0524e3c62905883109),(2,p 0x2a52503452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t12810_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,6,3,0,4] [] [] t12810 = true := by
  decide +kernel
def t12809 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t12809_ok : checkTreeNode 11 72 7 [0,1,0,5,6,2,0,3,0,4] [] [] t12809 = true := by
  decide +kernel
def t12808 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12808_ok : checkTreeNode 11 72 7 [0,1,6,5,0,2,0,3,0,4] [] [] t12808 = true := by
  decide +kernel
def t12807 : CertTree := (.advance 0 2 t30810)
theorem t12807_ok : checkTreeNode 11 72 7 [6,1,0,5,0,2,0,3,0,4] [] [] t12807 = true := by
  dsimp only [t12807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30810_ok]
  decide +kernel
def t12806 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12806_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,3,0,4] [6] [] t12806 = true := by
  decide +kernel
def t12805 : CertTree := (.branch false t30804 [(2,t30805),(3,t30806),(4,t30807),(6,t30808),(8,t30809)])
theorem t12805_ok : checkTreeNode 11 72 7 [5,1,0,0,0,2,0,3,0,4] [] [] t12805 = true := by
  dsimp only [t12805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30804_ok,t30805_ok,t30806_ok,t30807_ok,t30808_ok,t30809_ok]
  decide +kernel
def t12804 : CertTree := (.branch false t30798 [(2,t30799),(3,t30800),(4,t30801),(6,t30802),(8,t30803)])
theorem t12804_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,3,0,6] [] [] t12804 = true := by
  dsimp only [t12804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30798_ok,t30799_ok,t30800_ok,t30801_ok,t30802_ok,t30803_ok]
  decide +kernel
def t12803 : CertTree := (.branch false t30792 [(2,t30793),(3,t30794),(4,t30795),(6,t30796),(9,t30797)])
theorem t12803_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,3,6,0] [] [] t12803 = true := by
  dsimp only [t12803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30792_ok,t30793_ok,t30794_ok,t30795_ok,t30796_ok,t30797_ok]
  decide +kernel
def t12802 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f34518828c2),(2,p 0x1554a4a0524e3cd2c418820c2),(2,p 0xaaa525034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12802_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,6,3,0,0] [] [] t12802 = true := by
  decide +kernel
def t12801 : CertTree := (.dual 80 [(6,p 0x2aa94941528e612728f34618830c2),(2,p 0x1554a4a089073091c318818c2),(1,p 0x55325280e18c4),(16,p 0x2a4a52)] [])
theorem t12801_ok : checkTreeNode 11 72 7 [4,1,0,0,6,2,0,3,0,0] [] [] t12801 = true := by
  decide +kernel
def t12800 : CertTree := (.dual 10003 [(417,p 0x2aa94941528e626414834618830c2),(416,p 0x2aa94941324e61e314824418820c2),(417,p 0x2aa94941120e61a314824418820c2),(2083,p 0x2a4a52)] [])
theorem t12800_ok : checkTreeNode 11 72 7 [4,1,0,6,0,2,0,3,0,0] [] [] t12800 = true := by
  decide +kernel
def t12799 : CertTree := (.dual 9999 [(294,p 0x2aa94941528e62268c41862083102),(588,p 0x2aa94941320e61e68841842082102),(294,p 0x2aa94941120e61a68841842082102),(1177,p 0x2aa92940f1ce61a2108),(3529,p 0x5294)] [])
theorem t12799_ok : checkTreeNode 11 72 7 [4,1,6,0,0,2,0,3,0,0] [] [] t12799 = true := by
  decide +kernel
def t12798 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t12798_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,3,0,0] [6] [] t12798 = true := by
  decide +kernel
def t4061 : CertTree := (.branch false t12818 [(0,t12819),(2,t12820),(3,t12821),(4,t12822),(6,t12823)])
theorem t4061_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,3,5,4] [] [] t4061 = true := by
  dsimp only [t4061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12818_ok,t12819_ok,t12820_ok,t12821_ok,t12822_ok,t12823_ok]
  decide +kernel
def t4060 : CertTree := (.dual 25 [(1,p 0x15292814938949889e58a3109),(1,p 0xa94940a49c8964883109),(1,p 0xa94940a49c7964883109),(1,p 0xa94940a49c7964883107),(2,p 0x5884205),(1,p 0xa5285),(2,p 0x5)] [])
theorem t4060_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,5,3,0,4] [] [] t4060 = true := by
  decide +kernel
def t4059 : CertTree := (.branch false t12812 [(0,t12813),(2,t12814),(3,t12815),(6,t12816),(8,t12817)])
theorem t4059_ok : checkTreeNode 11 72 6 [0,1,0,0,5,2,0,3,0,4] [] [] t4059 = true := by
  dsimp only [t4059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12812_ok,t12813_ok,t12814_ok,t12815_ok,t12816_ok,t12817_ok]
  decide +kernel
def t4058 : CertTree := (.branch false t12806 [(0,t12807),(2,t12808),(4,t12809),(6,t12810),(8,t12811)])
theorem t4058_ok : checkTreeNode 11 72 6 [0,1,0,5,0,2,0,3,0,4] [] [] t4058 = true := by
  dsimp only [t4058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12806_ok,t12807_ok,t12808_ok,t12809_ok,t12810_ok,t12811_ok]
  decide +kernel
def t4057 : CertTree := (.dual 10000 [(510,p 0x1529282a51cc44d18830c410d),(612,p 0x1529282241cc34b1083084107),(205,p 0x1529282239cc34b1083084107),(612,p 0x2a52504473986884207),(204,p 0x25290a5285),(2245,p 0x3)] [])
theorem t4057_ok : checkTreeNode 11 72 6 [0,1,5,0,0,2,0,3,0,4] [] [] t4057 = true := by
  decide +kernel
def t4056 : CertTree := (.advance 0 2 t12805)
theorem t4056_ok : checkTreeNode 11 72 6 [5,1,0,0,0,2,0,3,0,4] [] [] t4056 = true := by
  dsimp only [t4056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12805_ok]
  decide +kernel
def t4055 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4055_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,3,0,4] [5] [] t4055 = true := by
  decide +kernel
def t4054 : CertTree := (.branch false t12798 [(2,t12799),(3,t12800),(4,t12801),(6,t12802),(8,t12803),(9,t12804)])
theorem t4054_ok : checkTreeNode 11 72 6 [4,1,0,0,0,2,0,3,0,0] [] [] t4054 = true := by
  dsimp only [t4054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12798_ok,t12799_ok,t12800_ok,t12801_ok,t12802_ok,t12803_ok,t12804_ok]
  decide +kernel
def t954 : CertTree := (.branch false t4055 [(0,t4056),(2,t4057),(3,t4058),(4,t4059),(6,t4060),(8,t4061)])
theorem t954_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,3,0,4] [] [] t954 = true := by
  dsimp only [t954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4055_ok,t4056_ok,t4057_ok,t4058_ok,t4059_ok,t4060_ok,t4061_ok]
  decide +kernel
def t953 : CertTree := (.dual 10002 [(1667,p 0x54a52452904c939869a4883107),(833,p 0xa94a48a5206923863105),(833,p 0x54a5246884205),(834,p 0x14a505)] [])
theorem t953_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,3,4,0] [] [] t953 = true := by
  decide +kernel
def t952 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e68a310b),(2,p 0x2aa94940a49c79a5883109),(2,p 0x1554a4a06963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t952_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,4,3,0,0] [] [] t952 = true := by
  decide +kernel
def t951 : CertTree := (.dual 9999 [(571,p 0x55529282a51cc28e51e68c310d),(858,p 0x55529281e39cc1ce51a3863107),(285,p 0x54a4a43863105),(286,p 0xa929485),(2857,p 0x14a503)] [])
theorem t951_ok : checkTreeNode 11 72 5 [0,1,0,0,4,2,0,3,0,0] [] [] t951 = true := by
  decide +kernel
def t950 : CertTree := (.dual 16 [(1,p 0x55529282a51cc44829068c3109),(1,p 0x55529282241cc3462904883109),(4,p 0xa929485)] [])
theorem t950_ok : checkTreeNode 11 72 5 [0,1,0,4,0,2,0,3,0,0] [] [] t950 = true := by
  decide +kernel
def t949 : CertTree := (.dual 16 [(1,p 0x55529282649cc3cd18830c4109),(1,p 0x55529282241cc3c91083084107),(1,p 0x55529281e39cc3491083084107),(1,p 0xa94948f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t949_ok : checkTreeNode 11 72 5 [0,1,4,0,0,2,0,3,0,0] [] [] t949 = true := by
  decide +kernel
def t948 : CertTree := (.advance 0 2 t4054)
theorem t948_ok : checkTreeNode 11 72 5 [4,1,0,0,0,2,0,3,0,0] [] [] t948 = true := by
  dsimp only [t948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4054_ok]
  decide +kernel
def t947 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e68a310b),(2,p 0xaaa525054839879a5883109),(2,p 0xaaa52503c73986963863107),(1,p 0xa94948739c5884205),(9,p 0x14a503)] [])
theorem t947_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,3,0,0] [4] [] t947 = true := by
  decide +kernel
def t160 : CertTree := (.dual 16 [(2,p 0xaaaa9483913cb14830a4107),(1,p 0xaaa890838f3c91083084107),(1,p 0x1529291e5884207),(4,p 0x14a503)] [])
theorem t160_ok : checkTreeNode 11 72 4 [0,1,3,0,0,0,2,0,0,0] [] [] t160 = true := by
  decide +kernel
def t158 : CertTree := (.dual 30 [(1,p 0x1555529072a89e68a310b),(2,p 0x1555529072279a5883109),(2,p 0x55529081e6963863107),(1,p 0x1529291a5884205),(9,p 0x14a503)] [])
theorem t158_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,2,0,0,0] [3] [] t158 = true := by
  decide +kernel
def t155 : CertTree := (.branch false t947 [(0,t948),(2,t949),(3,t950),(4,t951),(6,t952),(8,t953),(9,t954)])
theorem t155_ok : checkTreeNode 11 72 4 [0,1,0,0,0,2,0,3,0,0] [] [] t155 = true := by
  dsimp only [t155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t947_ok,t948_ok,t949_ok,t950_ok,t951_ok,t952_ok,t953_ok,t954_ok]
  decide +kernel
end Pure11L72
