import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t24359 : CertTree := (.conflictDup 6 8 8 10)
theorem t24359_ok : checkTreeNode 12 85 9 [1,0,2,0,3,0,7,6,8,5,4] [] [] t24359 = true := by
  decide +kernel
def t24358 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24358_ok : checkTreeNode 12 85 9 [1,0,2,0,3,8,7,6,0,5,4] [] [] t24358 = true := by
  decide +kernel
def t24357 : CertTree := (.conflictDup 2 5 6 8)
theorem t24357_ok : checkTreeNode 12 85 9 [1,0,2,8,3,0,7,6,0,5,4] [] [] t24357 = true := by
  decide +kernel
def t24356 : CertTree := (.conflictDup 0 2 9 11)
theorem t24356_ok : checkTreeNode 12 85 9 [1,8,2,0,3,0,7,6,0,5,4] [] [] t24356 = true := by
  decide +kernel
def t24355 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24355_ok : checkTreeNode 12 85 9 [1,0,2,0,3,0,7,6,0,5,4] [8] [] t24355 = true := by
  decide +kernel
def t24354 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t24354_ok : checkTreeNode 12 85 9 [1,0,2,0,3,7,0,6,8,5,4] [] [] t24354 = true := by
  decide +kernel
def t24353 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24353_ok : checkTreeNode 12 85 9 [1,0,2,0,3,7,8,6,0,5,4] [] [] t24353 = true := by
  decide +kernel
def t24352 : CertTree := (.conflictDup 2 4 4 6)
theorem t24352_ok : checkTreeNode 12 85 9 [1,0,2,8,3,7,0,6,0,5,4] [] [] t24352 = true := by
  decide +kernel
def t24351 : CertTree := (.conflictDup 0 2 9 11)
theorem t24351_ok : checkTreeNode 12 85 9 [1,8,2,0,3,7,0,6,0,5,4] [] [] t24351 = true := by
  decide +kernel
def t24350 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24350_ok : checkTreeNode 12 85 9 [1,0,2,0,3,7,0,6,0,5,4] [8] [] t24350 = true := by
  decide +kernel
def t24349 : CertTree := (.conflictDup 6 8 8 10)
theorem t24349_ok : checkTreeNode 12 85 9 [1,0,2,0,3,0,6,7,8,5,4] [] [] t24349 = true := by
  decide +kernel
def t24348 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x5a5214840e1882)] [])
theorem t24348_ok : checkTreeNode 12 85 9 [1,0,2,0,3,8,6,7,0,5,4] [] [] t24348 = true := by
  decide +kernel
def t24347 : CertTree := (.conflictDup 2 5 6 8)
theorem t24347_ok : checkTreeNode 12 85 9 [1,0,2,8,3,0,6,7,0,5,4] [] [] t24347 = true := by
  decide +kernel
def t24346 : CertTree := (.conflictDup 0 2 9 11)
theorem t24346_ok : checkTreeNode 12 85 9 [1,8,2,0,3,0,6,7,0,5,4] [] [] t24346 = true := by
  decide +kernel
def t24345 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24345_ok : checkTreeNode 12 85 9 [1,0,2,0,3,0,6,7,0,5,4] [8] [] t24345 = true := by
  decide +kernel
def t11540 : CertTree := (.dual 10000 [(588,p 0x2e990628f1883162882),(294,p 0x2a890628d1883162882),(147,p 0x2278e628b14830e1882),(589,p 0x3cd18c50e1882)] [])
theorem t11540_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,0,6,7,5,4] [] [] t11540 = true := by
  decide +kernel
def t11539 : CertTree := (.branch false t24355 [(1,t24356),(3,t24357),(5,t24358),(8,t24359)])
theorem t11539_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,7,6,0,5,4] [] [] t11539 = true := by
  dsimp only [t11539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24355_ok,t24356_ok,t24357_ok,t24358_ok,t24359_ok]
  decide +kernel
def t11538 : CertTree := (.branch false t24350 [(1,t24351),(3,t24352),(6,t24353),(8,t24354)])
theorem t11538_ok : checkTreeNode 12 85 8 [1,0,2,0,3,7,0,6,0,5,4] [] [] t11538 = true := by
  dsimp only [t11538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24350_ok,t24351_ok,t24352_ok,t24353_ok,t24354_ok]
  decide +kernel
def t11537 : CertTree := (.conflictDup 2 4 9 11)
theorem t11537_ok : checkTreeNode 12 85 8 [1,0,2,7,3,0,0,6,0,5,4] [] [] t11537 = true := by
  decide +kernel
def t11536 : CertTree := (.conflictDup 1 3 9 11)
theorem t11536_ok : checkTreeNode 12 85 8 [1,7,2,0,3,0,0,6,0,5,4] [] [] t11536 = true := by
  decide +kernel
def t11535 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11535_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,0,6,0,5,4] [7] [] t11535 = true := by
  decide +kernel
def t11534 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11534_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,0,7,5,4] [] [] t11534 = true := by
  decide +kernel
def t11533 : CertTree := (.branch false t24345 [(1,t24346),(3,t24347),(5,t24348),(8,t24349)])
theorem t11533_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,7,0,5,4] [] [] t11533 = true := by
  dsimp only [t11533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24345_ok,t24346_ok,t24347_ok,t24348_ok,t24349_ok]
  decide +kernel
def t11532 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11532_ok : checkTreeNode 12 85 8 [1,0,2,0,3,7,6,0,0,5,4] [] [] t11532 = true := by
  decide +kernel
def t11531 : CertTree := (.conflictDup 2 4 9 11)
theorem t11531_ok : checkTreeNode 12 85 8 [1,0,2,7,3,0,6,0,0,5,4] [] [] t11531 = true := by
  decide +kernel
def t11530 : CertTree := (.conflictDup 1 3 9 11)
theorem t11530_ok : checkTreeNode 12 85 8 [1,7,2,0,3,0,6,0,0,5,4] [] [] t11530 = true := by
  decide +kernel
def t11529 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11529_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,0,0,5,4] [7] [] t11529 = true := by
  decide +kernel
def t11528 : CertTree := (.dual 10001 [(196,p 0x2e990628f1883162882),(196,p 0x26890628d1483122082),(784,p 0x2688e628d1483122082),(197,p 0x2288e628b1483121882),(392,p 0x44d18c50e1882),(196,p 0x318c)] [])
theorem t11528_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,0,5,7,6,4] [] [] t11528 = true := by
  decide +kernel
def t11527 : CertTree := (.dual 10000 [(357,p 0xb96940b49c990628f1883162882),(536,p 0xb96940b49c890628d1883162882),(178,p 0xb94940949c890628b14830e1882),(536,p 0x12948d18c50e1882)] [])
theorem t11527_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,7,5,0,6,4] [] [] t11527 = true := by
  decide +kernel
def t11526 : CertTree := (.conflictDup 4 6 9 11)
theorem t11526_ok : checkTreeNode 12 85 8 [1,0,2,0,3,7,0,5,0,6,4] [] [] t11526 = true := by
  decide +kernel
def t11525 : CertTree := (.conflictDup 3 5 9 11)
theorem t11525_ok : checkTreeNode 12 85 8 [1,0,2,7,3,0,0,5,0,6,4] [] [] t11525 = true := by
  decide +kernel
def t11524 : CertTree := (.conflictDup 0 3 9 11)
theorem t11524_ok : checkTreeNode 12 85 8 [1,7,2,0,3,0,0,5,0,6,4] [] [] t11524 = true := by
  decide +kernel
def t11523 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11523_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,0,5,0,6,4] [7] [] t11523 = true := by
  decide +kernel
def t11522 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11522_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,5,0,7,6,4] [] [] t11522 = true := by
  decide +kernel
def t11521 : CertTree := (.dual 10000 [(357,p 0xb96940b49c990628f1883162882),(536,p 0xb96940b49c890628d1883162882),(178,p 0xb94940949c890628b14830e1882),(536,p 0x12948d18c50e1882)] [])
theorem t11521_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,5,7,0,6,4] [] [] t11521 = true := by
  decide +kernel
def t11520 : CertTree := (.conflictDup 4 6 9 11)
theorem t11520_ok : checkTreeNode 12 85 8 [1,0,2,0,3,7,5,0,0,6,4] [] [] t11520 = true := by
  decide +kernel
def t11519 : CertTree := (.conflictDup 3 5 9 11)
theorem t11519_ok : checkTreeNode 12 85 8 [1,0,2,7,3,0,5,0,0,6,4] [] [] t11519 = true := by
  decide +kernel
def t11518 : CertTree := (.conflictDup 0 3 9 11)
theorem t11518_ok : checkTreeNode 12 85 8 [1,7,2,0,3,0,5,0,0,6,4] [] [] t11518 = true := by
  decide +kernel
def t11517 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11517_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,5,0,0,6,4] [7] [] t11517 = true := by
  decide +kernel
def t11516 : CertTree := (.dual 8 [(1,p 0x5d120e60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t11516_ok : checkTreeNode 12 85 8 [1,0,2,0,3,5,0,0,7,6,4] [] [] t11516 = true := by
  decide +kernel
def t11515 : CertTree := (.dual 10000 [(500,p 0xb96941320e610728d1883162882),(833,p 0xb96941320e610728d18830e1882),(667,p 0x4a521ce70e1882)] [])
theorem t11515_ok : checkTreeNode 12 85 8 [1,0,2,0,3,5,0,7,0,6,4] [] [] t11515 = true := by
  decide +kernel
def t11514 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0614829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11514_ok : checkTreeNode 12 85 8 [1,0,2,0,3,5,7,0,0,6,4] [] [] t11514 = true := by
  decide +kernel
def t11513 : CertTree := (.conflictDup 3 5 9 11)
theorem t11513_ok : checkTreeNode 12 85 8 [1,0,2,7,3,5,0,0,0,6,4] [] [] t11513 = true := by
  decide +kernel
def t11512 : CertTree := (.conflictDup 0 3 9 11)
theorem t11512_ok : checkTreeNode 12 85 8 [1,7,2,0,3,5,0,0,0,6,4] [] [] t11512 = true := by
  decide +kernel
def t11511 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11511_ok : checkTreeNode 12 85 8 [1,0,2,0,3,5,0,0,0,6,4] [7] [] t11511 = true := by
  decide +kernel
def t11510 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11510_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,0,7,4,5] [] [] t11510 = true := by
  decide +kernel
def t11509 : CertTree := (.dual 10000 [(357,p 0xb96940b49c990628f1883162882),(536,p 0xb96940b49c890628d1883162882),(178,p 0xb94940949c890628b14830e1882),(536,p 0x12948d18c50e1882)] [])
theorem t11509_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,7,0,4,5] [] [] t11509 = true := by
  decide +kernel
def t11508 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t11508_ok : checkTreeNode 12 85 8 [1,0,2,0,3,7,6,0,0,4,5] [] [] t11508 = true := by
  decide +kernel
def t11507 : CertTree := (.conflictDup 2 4 9 11)
theorem t11507_ok : checkTreeNode 12 85 8 [1,0,2,7,3,0,6,0,0,4,5] [] [] t11507 = true := by
  decide +kernel
def t11506 : CertTree := (.conflictDup 1 3 9 11)
theorem t11506_ok : checkTreeNode 12 85 8 [1,7,2,0,3,0,6,0,0,4,5] [] [] t11506 = true := by
  decide +kernel
def t11505 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11505_ok : checkTreeNode 12 85 8 [1,0,2,0,3,0,6,0,0,4,5] [7] [] t11505 = true := by
  decide +kernel
def t4638 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4638_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,0,6,5,4] [] [] t4638 = true := by
  decide +kernel
def t4637 : CertTree := (.branch false t11535 [(1,t11536),(3,t11537),(5,t11538),(6,t11539),(8,t11540)])
theorem t4637_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,6,0,5,4] [] [] t4637 = true := by
  dsimp only [t4637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11535_ok,t11536_ok,t11537_ok,t11538_ok,t11539_ok,t11540_ok]
  decide +kernel
def t4636 : CertTree := (.branch false t11529 [(1,t11530),(3,t11531),(5,t11532),(7,t11533),(8,t11534)])
theorem t4636_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,6,0,0,5,4] [] [] t4636 = true := by
  dsimp only [t4636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11529_ok,t11530_ok,t11531_ok,t11532_ok,t11533_ok,t11534_ok]
  decide +kernel
def t4635 : CertTree := (.conflictDup 4 6 9 11)
theorem t4635_ok : checkTreeNode 12 85 7 [1,0,2,0,3,6,0,0,0,5,4] [] [] t4635 = true := by
  decide +kernel
def t4634 : CertTree := (.conflictDup 3 5 9 11)
theorem t4634_ok : checkTreeNode 12 85 7 [1,0,2,6,3,0,0,0,0,5,4] [] [] t4634 = true := by
  decide +kernel
def t4633 : CertTree := (.conflictDup 0 3 9 11)
theorem t4633_ok : checkTreeNode 12 85 7 [1,6,2,0,3,0,0,0,0,5,4] [] [] t4633 = true := by
  decide +kernel
def t4632 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4632_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,0,0,5,4] [6] [] t4632 = true := by
  decide +kernel
def t4631 : CertTree := (.branch false t11523 [(1,t11524),(3,t11525),(5,t11526),(6,t11527),(8,t11528)])
theorem t4631_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,5,0,6,4] [] [] t4631 = true := by
  dsimp only [t4631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11523_ok,t11524_ok,t11525_ok,t11526_ok,t11527_ok,t11528_ok]
  decide +kernel
def t4630 : CertTree := (.dual 10001 [(263,p 0x2e5a922d482ea92628d1883162882),(1053,p 0x2e5a922d482688e628d1483122082),(263,p 0x5cb524529044d18c50e1882)] [])
theorem t4630_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,5,6,0,4] [] [] t4630 = true := by
  decide +kernel
def t4629 : CertTree := (.dual 10001 [(851,p 0x2eb96940b49c990628f1883162882),(106,p 0x2eb96940a49c890628b1483122082),(54,p 0xb9294911cc50e1882),(585,p 0x2e4a5218c60e1882)] [])
theorem t4629_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,6,5,0,0,4] [] [] t4629 = true := by
  decide +kernel
def t4628 : CertTree := (.dual 10000 [(833,p 0x2eb96941324e610728d1883162882),(417,p 0x2eb96941320e610728b14830e1882),(417,p 0x2e4a521ce70e1882)] [])
theorem t4628_ok : checkTreeNode 12 85 7 [1,0,2,0,3,6,0,5,0,0,4] [] [] t4628 = true := by
  decide +kernel
def t4627 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t4627_ok : checkTreeNode 12 85 7 [1,0,2,6,3,0,0,5,0,0,4] [] [] t4627 = true := by
  decide +kernel
def t4626 : CertTree := (.dual 10001 [(909,p 0x2eb96941344831468a41852082902),(455,p 0xbae4a5044f1cc5162906),(909,p 0x5c94a479a318a),(454,p 0x5c94a439ce),(455,p 0x94a439ce)] [])
theorem t4626_ok : checkTreeNode 12 85 7 [1,6,2,0,3,0,0,5,0,0,4] [] [] t4626 = true := by
  decide +kernel
def t4625 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t4625_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,5,0,0,4] [6] [] t4625 = true := by
  decide +kernel
def t4624 : CertTree := (.branch false t11517 [(1,t11518),(3,t11519),(5,t11520),(7,t11521),(8,t11522)])
theorem t4624_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,5,0,0,6,4] [] [] t4624 = true := by
  dsimp only [t4624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11517_ok,t11518_ok,t11519_ok,t11520_ok,t11521_ok,t11522_ok]
  decide +kernel
def t4623 : CertTree := (.dual 10000 [(234,p 0x2e5a925cb41c992628d1883162882),(235,p 0x2e5a925cb41c890628b1483162882),(156,p 0x2e5a924c941c78e628b14830e1882),(1250,p 0x2e5a924c841c78e628b14830e1882),(156,p 0xb96a49321071e398a10840e1882)] [])
theorem t4623_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,5,0,6,0,4] [] [] t4623 = true := by
  decide +kernel
def t4622 : CertTree := (.dual 10001 [(851,p 0x2eb96940b49c990628f1883162882),(106,p 0x2eb96940a49c890628b1483122082),(54,p 0xb9294911cc50e1882),(585,p 0x2e4a5218c60e1882)] [])
theorem t4622_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,5,6,0,0,4] [] [] t4622 = true := by
  decide +kernel
def t4621 : CertTree := (.dual 10002 [(336,p 0x2ebae5a0e290614828f1c831a3082),(201,p 0x2ebae520e250612828f18831a3082),(537,p 0xbaea90838d14830e1882),(604,p 0x5d321080e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t4621_ok : checkTreeNode 12 85 7 [1,0,2,0,3,6,5,0,0,0,4] [] [] t4621 = true := by
  decide +kernel
def t4620 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t4620_ok : checkTreeNode 12 85 7 [1,0,2,6,3,0,5,0,0,0,4] [] [] t4620 = true := by
  decide +kernel
def t4619 : CertTree := (.dual 10001 [(909,p 0x2ebae4a0e44831468a41852082902),(455,p 0xbae990838f1cc5162906),(909,p 0x5d321081a318a),(454,p 0xba64210),(455,p 0x4a52)] [])
theorem t4619_ok : checkTreeNode 12 85 7 [1,6,2,0,3,0,5,0,0,0,4] [] [] t4619 = true := by
  decide +kernel
def t4618 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t4618_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,5,0,0,0,4] [6] [] t4618 = true := by
  decide +kernel
def t4617 : CertTree := (.branch false t11511 [(1,t11512),(3,t11513),(6,t11514),(7,t11515),(8,t11516)])
theorem t4617_ok : checkTreeNode 12 85 7 [1,0,2,0,3,5,0,0,0,6,4] [] [] t4617 = true := by
  dsimp only [t4617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11511_ok,t11512_ok,t11513_ok,t11514_ok,t11515_ok,t11516_ok]
  decide +kernel
def t4616 : CertTree := (.dual 10003 [(313,p 0x2e5a925d728e612728f1c831a3082),(312,p 0x2e5a925d320e610728d1883122082),(625,p 0x2e5a925511ce60e728d14830e1882),(312,p 0x2e5a924cf1ce60e1882),(313,p 0xb94a4911ce70e1882)] [])
theorem t4616_ok : checkTreeNode 12 85 7 [1,0,2,0,3,5,0,0,6,0,4] [] [] t4616 = true := by
  decide +kernel
def t4615 : CertTree := (.dual 10000 [(833,p 0x2eb96941324e610728d1883162882),(417,p 0x2eb96941320e610728b14830e1882),(417,p 0x2e4a521ce70e1882)] [])
theorem t4615_ok : checkTreeNode 12 85 7 [1,0,2,0,3,5,0,6,0,0,4] [] [] t4615 = true := by
  decide +kernel
def t4614 : CertTree := (.dual 10002 [(336,p 0x2ebae5a0e290614828f1c831a3082),(201,p 0x2ebae520e250612828f18831a3082),(537,p 0xbaea90838d14830e1882),(604,p 0x5d321080e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t4614_ok : checkTreeNode 12 85 7 [1,0,2,0,3,5,6,0,0,0,4] [] [] t4614 = true := by
  decide +kernel
def t4613 : CertTree := (.conflictDup 2 4 4 6)
theorem t4613_ok : checkTreeNode 12 85 7 [1,0,2,6,3,5,0,0,0,0,4] [] [] t4613 = true := by
  decide +kernel
def t4612 : CertTree := (.conflictDup 1 3 4 6)
theorem t4612_ok : checkTreeNode 12 85 7 [1,6,2,0,3,5,0,0,0,0,4] [] [] t4612 = true := by
  decide +kernel
def t4611 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t4611_ok : checkTreeNode 12 85 7 [1,0,2,0,3,5,0,0,0,0,4] [6] [] t4611 = true := by
  decide +kernel
def t4610 : CertTree := (.dual 16 [(1,p 0xbae990628d1883162882),(1,p 0x9a278e628b14830e1882),(1,p 0x99e78c628910830e1882)] [])
theorem t4610_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,0,6,4,5] [] [] t4610 = true := by
  decide +kernel
def t4609 : CertTree := (.dual 10002 [(119,p 0x172d282e890628d1883162882),(595,p 0x172d282a890628d1883162882),(119,p 0x172d282a890628b1483162882),(477,p 0x172d2822890628b14830e1882),(357,p 0x4a523cd18c50e1882)] [])
theorem t4609_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,6,0,4,5] [] [] t4609 = true := by
  decide +kernel
def t4608 : CertTree := (.branch false t11505 [(1,t11506),(3,t11507),(5,t11508),(7,t11509),(8,t11510)])
theorem t4608_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,6,0,0,4,5] [] [] t4608 = true := by
  dsimp only [t4608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11505_ok,t11506_ok,t11507_ok,t11508_ok,t11509_ok,t11510_ok]
  decide +kernel
def t4607 : CertTree := (.conflictDup 4 6 9 11)
theorem t4607_ok : checkTreeNode 12 85 7 [1,0,2,0,3,6,0,0,0,4,5] [] [] t4607 = true := by
  decide +kernel
def t4606 : CertTree := (.conflictDup 3 5 9 11)
theorem t4606_ok : checkTreeNode 12 85 7 [1,0,2,6,3,0,0,0,0,4,5] [] [] t4606 = true := by
  decide +kernel
def t4605 : CertTree := (.conflictDup 0 3 9 11)
theorem t4605_ok : checkTreeNode 12 85 7 [1,6,2,0,3,0,0,0,0,4,5] [] [] t4605 = true := by
  decide +kernel
def t4604 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4604_ok : checkTreeNode 12 85 7 [1,0,2,0,3,0,0,0,0,4,5] [6] [] t4604 = true := by
  decide +kernel
def t1589 : CertTree := (.branch false t4632 [(1,t4633),(3,t4634),(5,t4635),(6,t4636),(7,t4637),(8,t4638)])
theorem t1589_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,0,5,4] [] [] t1589 = true := by
  dsimp only [t1589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4632_ok,t4633_ok,t4634_ok,t4635_ok,t4636_ok,t4637_ok,t4638_ok]
  decide +kernel
def t1588 : CertTree := (.dual 10002 [(455,p 0x5cb524baa990628d1883162882),(227,p 0x5cb524aa678e628b14830e1882),(454,p 0x5cb524aa278e628b14830e1882),(682,p 0x5cb5249a278e628b14830e1882),(227,p 0xb94a4933cd18c50e1882)] [])
theorem t1588_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,5,0,4] [] [] t1588 = true := by
  decide +kernel
def t1587 : CertTree := (.branch false t4625 [(1,t4626),(3,t4627),(5,t4628),(6,t4629),(8,t4630),(9,t4631)])
theorem t1587_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,5,0,0,4] [] [] t1587 = true := by
  dsimp only [t1587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4625_ok,t4626_ok,t4627_ok,t4628_ok,t4629_ok,t4630_ok,t4631_ok]
  decide +kernel
def t1586 : CertTree := (.branch false t4618 [(1,t4619),(3,t4620),(5,t4621),(7,t4622),(8,t4623),(9,t4624)])
theorem t1586_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,5,0,0,0,4] [] [] t1586 = true := by
  dsimp only [t1586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4618_ok,t4619_ok,t4620_ok,t4621_ok,t4622_ok,t4623_ok,t4624_ok]
  decide +kernel
def t1585 : CertTree := (.branch false t4611 [(1,t4612),(3,t4613),(6,t4614),(7,t4615),(8,t4616),(9,t4617)])
theorem t1585_ok : checkTreeNode 12 85 6 [1,0,2,0,3,5,0,0,0,0,4] [] [] t1585 = true := by
  dsimp only [t1585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4611_ok,t4612_ok,t4613_ok,t4614_ok,t4615_ok,t4616_ok,t4617_ok]
  decide +kernel
def t1584 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t1584_ok : checkTreeNode 12 85 6 [1,0,2,5,3,0,0,0,0,0,4] [] [] t1584 = true := by
  decide +kernel
def t1583 : CertTree := (.dual 10000 [(833,p 0x5d75d344831468c41852082902),(834,p 0x5d74d13c73142908),(833,p 0x2e9a239ce)] [])
theorem t1583_ok : checkTreeNode 12 85 6 [1,5,2,0,3,0,0,0,0,0,4] [] [] t1583 = true := by
  decide +kernel
def t1582 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1582_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,0,0,4] [5] [] t1582 = true := by
  decide +kernel
def t1581 : CertTree := (.branch false t4604 [(1,t4605),(3,t4606),(5,t4607),(6,t4608),(7,t4609),(8,t4610)])
theorem t1581_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,0,4,5] [] [] t1581 = true := by
  dsimp only [t1581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4604_ok,t4605_ok,t4606_ok,t4607_ok,t4608_ok,t4609_ok,t4610_ok]
  decide +kernel
def t1580 : CertTree := (.dual 10000 [(833,p 0xb96b50b5a4baa890628d1883162882),(834,p 0x2e5ad42d692689e398a14840e1882)] [])
theorem t1580_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,5,4,0] [] [] t1580 = true := by
  decide +kernel
def t1579 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a890628d1883162882),(834,p 0x2e5ad45c94a089e398a14840e1882)] [])
theorem t1579_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,5,0,4,0] [] [] t1579 = true := by
  decide +kernel
def t1578 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628d1883162882),(834,p 0x2e5ad45d321071e398a14840e1882)] [])
theorem t1578_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,5,0,0,4,0] [] [] t1578 = true := by
  decide +kernel
def t1577 : CertTree := (.dual 10000 [(833,p 0xb96b5175d520e610728d1883162882),(834,p 0x2e5ad45d344739839ca14840e1882)] [])
theorem t1577_ok : checkTreeNode 12 85 6 [1,0,2,0,3,5,0,0,0,4,0] [] [] t1577 = true := by
  decide +kernel
def t1576 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1576_ok : checkTreeNode 12 85 6 [1,0,2,5,3,0,0,0,0,4,0] [] [] t1576 = true := by
  decide +kernel
def t1575 : CertTree := (.dual 10000 [(833,p 0xb96b5175d544831468c41852082902),(834,p 0xb96b5174d13c73142908)] [])
theorem t1575_ok : checkTreeNode 12 85 6 [1,5,2,0,3,0,0,0,0,4,0] [] [] t1575 = true := by
  decide +kernel
def t1574 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1574_ok : checkTreeNode 12 85 6 [1,0,2,0,3,0,0,0,0,4,0] [5] [] t1574 = true := by
  decide +kernel
def t389 : CertTree := (.branch false t1582 [(1,t1583),(3,t1584),(5,t1585),(6,t1586),(7,t1587),(8,t1588),(9,t1589)])
theorem t389_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,0,0,0,0,4] [] [] t389 = true := by
  dsimp only [t389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1582_ok,t1583_ok,t1584_ok,t1585_ok,t1586_ok,t1587_ok,t1588_ok,t1589_ok]
  decide +kernel
def t388 : CertTree := (.branch false t1574 [(1,t1575),(3,t1576),(5,t1577),(6,t1578),(7,t1579),(8,t1580),(10,t1581)])
theorem t388_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,0,0,0,4,0] [] [] t388 = true := by
  dsimp only [t388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1574_ok,t1575_ok,t1576_ok,t1577_ok,t1578_ok,t1579_ok,t1580_ok,t1581_ok]
  decide +kernel
def t387 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t387_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,0,0,4,0,0] [] [] t387 = true := by
  decide +kernel
def t386 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t386_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,0,4,0,0,0] [] [] t386 = true := by
  decide +kernel
def t385 : CertTree := (.dual 10000 [(139,p 0x175d75cb41c990628f1883162882),(139,p 0x175d75cb41c890628f1883162882),(416,p 0x175d75cb41c890628d1883162882),(695,p 0x175d74c841c78e628b14830e1882),(417,p 0x2ebaa890838f18c50e1882),(416,p 0x2e5294)] [])
theorem t385_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,4,0,0,0,0] [] [] t385 = true := by
  decide +kernel
def t384 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t384_ok : checkTreeNode 12 85 5 [1,0,2,0,3,4,0,0,0,0,0] [] [] t384 = true := by
  decide +kernel
def t383 : CertTree := (.dual 48 [(2,p 0x175d75d74c8314398818c3162882),(1,p 0xbaebae9a2398a18c4122082),(2,p 0xbaebae8a2398a18c4122082),(3,p 0x5d75d144f18c50e1882),(1,p 0x2e5a9444f18c60a1082),(15,p 0x5ad6)] [])
theorem t383_ok : checkTreeNode 12 85 5 [1,0,2,4,3,0,0,0,0,0,0] [] [] t383 = true := by
  decide +kernel
def t382 : CertTree := (.dual 40 [(2,p 0x175d75d344731468a41852082902),(1,p 0x175d75d344731468a41842082102),(3,p 0x175d74d144731458841842082102),(1,p 0xbae9a689e318a),(4,p 0x2eba689e318c)] [])
theorem t382_ok : checkTreeNode 12 85 5 [1,4,2,0,3,0,0,0,0,0,0] [] [] t382 = true := by
  decide +kernel
def t381 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f1883162882),(1,p 0x2ebaeba688e628d1483122082),(2,p 0x2ebaeba288e628d1083122082),(3,p 0xbaeba289e318a14840e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t381_ok : checkTreeNode 12 85 5 [1,0,2,0,3,0,0,0,0,0,0] [4] [] t381 = true := by
  decide +kernel
def t73 : CertTree := (.branch false t381 [(1,t382),(3,t383),(5,t384),(6,t385),(7,t386),(8,t387),(9,t388),(10,t389)])
theorem t73_ok : checkTreeNode 12 85 4 [1,0,2,0,3,0,0,0,0,0,0] [] [] t73 = true := by
  dsimp only [t73, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t381_ok,t382_ok,t383_ok,t384_ok,t385_ok,t386_ok,t387_ok,t388_ok,t389_ok]
  decide +kernel
def t72 : CertTree := (.dual 10001 [(60,p 0x2ebaeba689e39481ca3162882),(181,p 0x2ebaeba689e39481ca3122082),(964,p 0x2ebaeba689e314814a3122082),(60,p 0x2ebaeaa689e314814a3122082),(181,p 0x2ebae9a289e314814a3122082),(120,p 0x175d74513cd14a4122082),(121,p 0x5d74d144f14a50e1882)] [])
theorem t72_ok : checkTreeNode 12 85 4 [1,0,2,3,0,0,0,0,0,0,0] [] [] t72 = true := by
  decide +kernel
def t71 : CertTree := (.dual 10000 [(64,p 0x2ebaeba689e68c41852082902),(1019,p 0x2ebaeba689e68a41842082102),(63,p 0x2ebae9a689e68a41842082102),(128,p 0x2ebae9a289e58841842082102),(382,p 0x2ebae8a279a2908),(382,p 0x2eba689e69a2108),(64,p 0xbaa9a279a314a),(382,p 0x17294a2279a294a),(2739,p 0x5ad6)] [])
theorem t71_ok : checkTreeNode 12 85 4 [1,3,2,0,0,0,0,0,0,0,0] [] [] t71 = true := by
  decide +kernel
def t70 : CertTree := (.dual 48 [(2,p 0x5d75d75d344f1883162882),(1,p 0x5d75d74d13cd1483122082),(2,p 0x5d75d74513cd1083122082),(3,p 0x175d74513cd14840e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t70_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,0,0,0,0,0] [3] [] t70 = true := by
  decide +kernel
def t68 : CertTree := (.dual 10003 [(349,p 0x5d75d75cb39859ca44d34d),(297,p 0x5d75d744839841ca34d34d),(78,p 0x5d75d744739839ca3471c7),(658,p 0x2ebae8a239cc2c71c7),(13,p 0xbaea9084071c7),(259,p 0x2ebaa4210145),(13,p 0x5cb5284210145),(3333,p 0x16b583)] [])
theorem t68_ok : checkTreeNode 12 85 3 [0,0,0,0,2,1,0,0,0,0,0] [] [] t68 = true := by
  decide +kernel
def t67 : CertTree := (.dual 10000 [(306,p 0x5d75d75cb398890520f34d),(102,p 0x5d75d74c839878e520d2c9),(816,p 0x5d75d744839878c5209249),(103,p 0x5d75d13c739868c5209145),(408,p 0x175c94a439ce145),(153,p 0x2e5294145),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t67_ok : checkTreeNode 12 85 3 [0,0,0,2,0,1,0,0,0,0,0] [] [] t67 = true := by
  decide +kernel
def t66 : CertTree := (.dual 10000 [(769,p 0x5d75d74c839889a3106249),(385,p 0x5d75d744839879a2106249),(384,p 0x5d75d144839879221061c7),(385,p 0x5d75d13c739869221061c7),(3077,p 0x16b583)] [])
theorem t66_ok : checkTreeNode 12 85 3 [0,0,2,0,0,1,0,0,0,0,0] [] [] t66 = true := by
  decide +kernel
def t63 : CertTree := (.dual 48 [(2,p 0xbaebaeb9273113cd2cb),(1,p 0xbaebae990730f34b249),(2,p 0xbaebae890730f349249),(3,p 0xbaeba288e730d2c71c7),(1,p 0xb96a5111ce7162108145),(15,p 0x16b583)] [])
theorem t63_ok : checkTreeNode 12 85 3 [0,0,0,0,0,1,0,0,0,0,0] [2] [] t63 = true := by
  decide +kernel
def t60 : CertTree := (.dual 10003 [(93,p 0x5d72d492eba6498a3cd2cb),(561,p 0x5d72d492eba6418a3cd2cb),(94,p 0x5d72d492eba6418a3cb2cb),(327,p 0x5d72d492679e398a2c71c7),(514,p 0x5d72d492679a318a2c71c7),(93,p 0x175cb52479a318a2c7145),(94,p 0x175ca52439ce145),(280,p 0x5ad6143),(2991,p 0x16b583)] [])
theorem t60_ok : checkTreeNode 12 85 3 [0,0,0,0,1,0,0,0,2,0,0] [] [] t60 = true := by
  decide +kernel
def t59 : CertTree := (.dual 10000 [(345,p 0x5d75cb4a0ba2418a34d2cb),(345,p 0x5d75cb4a0aa2418a34b2cb),(689,p 0x5d75cb4a08a2418a34b1c7),(690,p 0x2e5294143),(1034,p 0x5ad6143),(2414,p 0x16b583)] [])
theorem t59_ok : checkTreeNode 12 85 3 [0,0,0,0,1,0,0,2,0,0,0] [] [] t59 = true := by
  decide +kernel
end Pure12L85
