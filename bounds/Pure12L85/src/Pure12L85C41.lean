import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t47757 : CertTree := (.dual 11 [(1,p 0x1320e60e728d1483122082),(1,p 0x1120e60e728b14830e1882)] [])
theorem t47757_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,0,6,9,3,5] [] [] t47757 = true := by
  decide +kernel
def t47756 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47756_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,9,6,0,3,5] [] [] t47756 = true := by
  decide +kernel
def t47755 : CertTree := (.conflictDup 2 4 4 6)
theorem t47755_ok : checkTreeNode 12 85 10 [1,0,2,9,7,4,0,6,0,3,5] [] [] t47755 = true := by
  decide +kernel
def t47754 : CertTree := (.conflictDup 1 3 4 6)
theorem t47754_ok : checkTreeNode 12 85 10 [1,9,2,0,7,4,0,6,0,3,5] [] [] t47754 = true := by
  decide +kernel
def t47753 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47753_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,0,6,0,3,5] [9] [] t47753 = true := by
  decide +kernel
def t47752 : CertTree := (.dual 11 [(1,p 0x1320e60e728d1483122082),(1,p 0x1120e60e728b14830e1882)] [])
theorem t47752_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,0,6,9,3,5] [] [] t47752 = true := by
  decide +kernel
def t47751 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47751_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,9,6,0,3,5] [] [] t47751 = true := by
  decide +kernel
def t47750 : CertTree := (.conflictDup 2 4 4 6)
theorem t47750_ok : checkTreeNode 12 85 10 [1,0,2,9,4,7,0,6,0,3,5] [] [] t47750 = true := by
  decide +kernel
def t47749 : CertTree := (.conflictDup 1 3 4 6)
theorem t47749_ok : checkTreeNode 12 85 10 [1,9,2,0,4,7,0,6,0,3,5] [] [] t47749 = true := by
  decide +kernel
def t47748 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47748_ok : checkTreeNode 12 85 10 [1,0,2,0,4,7,0,6,0,3,5] [9] [] t47748 = true := by
  decide +kernel
def t47747 : CertTree := (.dual 11 [(1,p 0x1320e60e728d1483122082),(1,p 0x1120e60e728b14830e1882)] [])
theorem t47747_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,0,7,9,3,5] [] [] t47747 = true := by
  decide +kernel
def t47746 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47746_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,9,7,0,3,5] [] [] t47746 = true := by
  decide +kernel
def t47745 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47745_ok : checkTreeNode 12 85 10 [1,0,2,9,4,6,0,7,0,3,5] [] [] t47745 = true := by
  decide +kernel
def t47744 : CertTree := (.conflictDup 0 2 4 6)
theorem t47744_ok : checkTreeNode 12 85 10 [1,9,2,0,4,6,0,7,0,3,5] [] [] t47744 = true := by
  decide +kernel
def t47743 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47743_ok : checkTreeNode 12 85 10 [1,0,2,0,4,6,0,7,0,3,5] [9] [] t47743 = true := by
  decide +kernel
def t24377 : CertTree := (.branch false t47753 [(1,t47754),(3,t47755),(6,t47756),(8,t47757)])
theorem t24377_ok : checkTreeNode 12 85 9 [1,0,2,0,7,4,0,6,0,3,5] [] [] t24377 = true := by
  dsimp only [t24377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47753_ok,t47754_ok,t47755_ok,t47756_ok,t47757_ok]
  decide +kernel
def t24376 : CertTree := (.branch false t47748 [(1,t47749),(3,t47750),(6,t47751),(8,t47752)])
theorem t24376_ok : checkTreeNode 12 85 9 [1,0,2,0,4,7,0,6,0,3,5] [] [] t24376 = true := by
  dsimp only [t24376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47748_ok,t47749_ok,t47750_ok,t47751_ok,t47752_ok]
  decide +kernel
def t24375 : CertTree := (.branch false t47743 [(1,t47744),(3,t47745),(6,t47746),(8,t47747)])
theorem t24375_ok : checkTreeNode 12 85 9 [1,0,2,0,4,6,0,7,0,3,5] [] [] t24375 = true := by
  dsimp only [t24375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47743_ok,t47744_ok,t47745_ok,t47746_ok,t47747_ok]
  decide +kernel
def t11654 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11654_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,0,7,3,5] [] [] t11654 = true := by
  decide +kernel
def t11653 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(139,p 0xb96940b49c890628b1483122082),(417,p 0x4a521cc60e1882),(208,p 0xe1882)] [])
theorem t11653_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,7,0,3,5] [] [] t11653 = true := by
  decide +kernel
def t11652 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11652_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,4,0,0,3,5] [] [] t11652 = true := by
  decide +kernel
def t11651 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t11651_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,4,0,0,3,5] [] [] t11651 = true := by
  decide +kernel
def t11650 : CertTree := (.conflictDup 0 2 9 11)
theorem t11650_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,4,0,0,3,5] [] [] t11650 = true := by
  decide +kernel
def t11649 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11649_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,0,0,3,5] [7] [] t11649 = true := by
  decide +kernel
def t11648 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11648_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,6,7,3,5] [] [] t11648 = true := by
  decide +kernel
def t11647 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11647_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,7,6,0,3,5] [] [] t11647 = true := by
  decide +kernel
def t11646 : CertTree := (.advance 9 11 t24377)
theorem t11646_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,0,6,0,3,5] [] [] t11646 = true := by
  dsimp only [t11646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24377_ok]
  decide +kernel
def t11645 : CertTree := (.dual 10003 [(455,p 0xb96941324e61e394818a3122082),(909,p 0xb96941120e61e314818a3122082),(909,p 0x12948f1ce60a1082)] [])
theorem t11645_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,0,6,0,3,5] [] [] t11645 = true := by
  decide +kernel
def t11644 : CertTree := (.conflictDup 0 2 9 11)
theorem t11644_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,0,6,0,3,5] [] [] t11644 = true := by
  decide +kernel
def t11643 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11643_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,6,0,3,5] [7] [] t11643 = true := by
  decide +kernel
def t11642 : CertTree := (.conflictDup 4 6 8 10)
theorem t11642_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,7,3,5] [] [] t11642 = true := by
  decide +kernel
def t11641 : CertTree := (.dual 10001 [(1129,p 0xb96941320e610728d1883122082),(323,p 0xb94941120e60e728b10830e1882),(483,p 0x4a521ce70e1882)] [])
theorem t11641_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,7,0,3,5] [] [] t11641 = true := by
  decide +kernel
def t11640 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11640_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,7,0,0,3,5] [] [] t11640 = true := by
  decide +kernel
def t11639 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t11639_ok : checkTreeNode 12 85 8 [1,0,2,7,6,4,0,0,0,3,5] [] [] t11639 = true := by
  decide +kernel
def t11638 : CertTree := (.conflictDup 0 2 9 11)
theorem t11638_ok : checkTreeNode 12 85 8 [1,7,2,0,6,4,0,0,0,3,5] [] [] t11638 = true := by
  decide +kernel
def t11637 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11637_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,0,3,5] [7] [] t11637 = true := by
  decide +kernel
def t11636 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t11636_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,6,7,3,5] [] [] t11636 = true := by
  decide +kernel
def t11635 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t11635_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,7,6,0,3,5] [] [] t11635 = true := by
  decide +kernel
def t11634 : CertTree := (.advance 9 11 t24376)
theorem t11634_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,0,6,0,3,5] [] [] t11634 = true := by
  dsimp only [t11634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24376_ok]
  decide +kernel
def t11633 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t11633_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,0,6,0,3,5] [] [] t11633 = true := by
  decide +kernel
def t11632 : CertTree := (.conflictDup 0 2 9 11)
theorem t11632_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,0,6,0,3,5] [] [] t11632 = true := by
  decide +kernel
def t11631 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11631_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,0,6,0,3,5] [7] [] t11631 = true := by
  decide +kernel
def t11630 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11630_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,0,7,3,5] [] [] t11630 = true := by
  decide +kernel
def t11629 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t11629_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,7,0,3,5] [] [] t11629 = true := by
  decide +kernel
def t11628 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11628_ok : checkTreeNode 12 85 8 [1,0,2,0,4,7,6,0,0,3,5] [] [] t11628 = true := by
  decide +kernel
def t11627 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t11627_ok : checkTreeNode 12 85 8 [1,0,2,7,4,0,6,0,0,3,5] [] [] t11627 = true := by
  decide +kernel
def t11626 : CertTree := (.conflictDup 0 2 9 11)
theorem t11626_ok : checkTreeNode 12 85 8 [1,7,2,0,4,0,6,0,0,3,5] [] [] t11626 = true := by
  decide +kernel
def t11625 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11625_ok : checkTreeNode 12 85 8 [1,0,2,0,4,0,6,0,0,3,5] [7] [] t11625 = true := by
  decide +kernel
def t11624 : CertTree := (.conflictDup 4 6 8 10)
theorem t11624_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,7,3,5] [] [] t11624 = true := by
  decide +kernel
def t11623 : CertTree := (.advance 9 11 t24375)
theorem t11623_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,7,0,3,5] [] [] t11623 = true := by
  dsimp only [t11623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24375_ok]
  decide +kernel
def t11622 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t11622_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,7,0,0,3,5] [] [] t11622 = true := by
  decide +kernel
def t11621 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t11621_ok : checkTreeNode 12 85 8 [1,0,2,7,4,6,0,0,0,3,5] [] [] t11621 = true := by
  decide +kernel
def t11620 : CertTree := (.conflictDup 0 2 9 11)
theorem t11620_ok : checkTreeNode 12 85 8 [1,7,2,0,4,6,0,0,0,3,5] [] [] t11620 = true := by
  decide +kernel
def t11619 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11619_ok : checkTreeNode 12 85 8 [1,0,2,0,4,6,0,0,0,3,5] [7] [] t11619 = true := by
  decide +kernel
def t4736 : CertTree := (.dual 10000 [(476,p 0xb96839344f1c83162882),(476,p 0xa92838f3cb1483121882),(715,p 0x990838f34910830e1882),(238,p 0x10840f34910830e1882)] [])
theorem t4736_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,6,3,5] [] [] t4736 = true := by
  decide +kernel
def t4735 : CertTree := (.dual 10002 [(732,p 0x172d2816939344f1883162882),(261,p 0x172d281493913cb1483122082),(139,p 0x1294912c910830e1882),(53,p 0x12948f2c910830e1882),(400,p 0x12948f14a50e1882),(53,p 0xd14a50e1882)] [])
theorem t4735_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,6,0,3,5] [] [] t4735 = true := by
  decide +kernel
def t4734 : CertTree := (.dual 10000 [(588,p 0x175cb41c5a0c44f1c831a2882),(588,p 0xba2420e34910830e1882),(589,p 0xaa2420e34910830e1882)] [])
theorem t4734_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,4,0,0,3,5] [] [] t4734 = true := by
  decide +kernel
def t4733 : CertTree := (.branch false t11649 [(1,t11650),(3,t11651),(5,t11652),(7,t11653),(8,t11654)])
theorem t4733_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,4,0,0,3,5] [] [] t4733 = true := by
  dsimp only [t4733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11649_ok,t11650_ok,t11651_ok,t11652_ok,t11653_ok,t11654_ok]
  decide +kernel
def t4732 : CertTree := (.conflictDup 2 4 9 11)
theorem t4732_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,4,0,0,3,5] [] [] t4732 = true := by
  decide +kernel
def t4731 : CertTree := (.conflictDup 1 3 9 11)
theorem t4731_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,4,0,0,3,5] [] [] t4731 = true := by
  decide +kernel
def t4730 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4730_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,0,3,5] [6] [] t4730 = true := by
  decide +kernel
def t4729 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(179,p 0xbaa49cc3cd1883122082),(178,p 0xba641cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t4729_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,6,3,5] [] [] t4729 = true := by
  decide +kernel
def t4728 : CertTree := (.branch false t11643 [(1,t11644),(3,t11645),(4,t11646),(6,t11647),(8,t11648)])
theorem t4728_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,6,0,3,5] [] [] t4728 = true := by
  dsimp only [t4728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11643_ok,t11644_ok,t11645_ok,t11646_ok,t11647_ok,t11648_ok]
  decide +kernel
def t4727 : CertTree := (.dual 10000 [(588,p 0x175cb41c5a0c44f1c831a2882),(588,p 0xba2420e34910830e1882),(589,p 0xaa2420e34910830e1882)] [])
theorem t4727_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,6,0,0,3,5] [] [] t4727 = true := by
  decide +kernel
def t4726 : CertTree := (.branch false t11637 [(1,t11638),(3,t11639),(6,t11640),(7,t11641),(8,t11642)])
theorem t4726_ok : checkTreeNode 12 85 7 [1,0,2,0,6,4,0,0,0,3,5] [] [] t4726 = true := by
  dsimp only [t4726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11637_ok,t11638_ok,t11639_ok,t11640_ok,t11641_ok,t11642_ok]
  decide +kernel
def t4725 : CertTree := (.conflictDup 2 4 9 11)
theorem t4725_ok : checkTreeNode 12 85 7 [1,0,2,6,0,4,0,0,0,3,5] [] [] t4725 = true := by
  decide +kernel
def t4724 : CertTree := (.conflictDup 1 3 9 11)
theorem t4724_ok : checkTreeNode 12 85 7 [1,6,2,0,0,4,0,0,0,3,5] [] [] t4724 = true := by
  decide +kernel
def t4723 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4723_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,0,3,5] [6] [] t4723 = true := by
  decide +kernel
def t4722 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4722_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,6,3,5] [] [] t4722 = true := by
  decide +kernel
def t4721 : CertTree := (.branch false t11631 [(1,t11632),(3,t11633),(5,t11634),(6,t11635),(8,t11636)])
theorem t4721_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,6,0,3,5] [] [] t4721 = true := by
  dsimp only [t4721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11631_ok,t11632_ok,t11633_ok,t11634_ok,t11635_ok,t11636_ok]
  decide +kernel
def t4720 : CertTree := (.branch false t11625 [(1,t11626),(3,t11627),(5,t11628),(7,t11629),(8,t11630)])
theorem t4720_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,6,0,0,3,5] [] [] t4720 = true := by
  dsimp only [t4720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11625_ok,t11626_ok,t11627_ok,t11628_ok,t11629_ok,t11630_ok]
  decide +kernel
def t4719 : CertTree := (.branch false t11619 [(1,t11620),(3,t11621),(6,t11622),(7,t11623),(8,t11624)])
theorem t4719_ok : checkTreeNode 12 85 7 [1,0,2,0,4,6,0,0,0,3,5] [] [] t4719 = true := by
  dsimp only [t4719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11619_ok,t11620_ok,t11621_ok,t11622_ok,t11623_ok,t11624_ok]
  decide +kernel
def t4718 : CertTree := (.conflictDup 2 4 9 11)
theorem t4718_ok : checkTreeNode 12 85 7 [1,0,2,6,4,0,0,0,0,3,5] [] [] t4718 = true := by
  decide +kernel
def t4717 : CertTree := (.conflictDup 1 3 9 11)
theorem t4717_ok : checkTreeNode 12 85 7 [1,6,2,0,4,0,0,0,0,3,5] [] [] t4717 = true := by
  decide +kernel
def t4716 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4716_ok : checkTreeNode 12 85 7 [1,0,2,0,4,0,0,0,0,3,5] [6] [] t4716 = true := by
  decide +kernel
def t1669 : CertTree := (.branch false t4730 [(1,t4731),(3,t4732),(4,t4733),(5,t4734),(7,t4735),(8,t4736)])
theorem t1669_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,0,3,5] [] [] t1669 = true := by
  dsimp only [t1669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4730_ok,t4731_ok,t4732_ok,t4733_ok,t4734_ok,t4735_ok,t4736_ok]
  decide +kernel
def t1668 : CertTree := (.dual 10002 [(39,p 0xb96b50b5a4b96839344f1c83162882),(581,p 0xb96b50b5a4b96839344f1883162882),(39,p 0xb96b50b5a4b94839144f1883162882),(194,p 0xb96b50b5a4a9283913cb1483122082),(775,p 0xb96b50b5a4890838f34910830e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1668_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,5,3,0] [] [] t1668 = true := by
  decide +kernel
def t1667 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2812939144d1483122082),(104,p 0xb96b5172d2812939144b1483122082),(208,p 0x5cb5a8b9694113cb1483122082),(105,p 0x2e5ad434b10840e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t1667_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,5,0,3,0] [] [] t1667 = true := by
  decide +kernel
def t1666 : CertTree := (.dual 10002 [(357,p 0xb96b5175cb41c520c44f1c83162882),(429,p 0xb96b5175ca41c4a0c3cd1883122082),(71,p 0xb96b51754941c420c3c910830e1882),(357,p 0x5cb5a8ba2420e3c910830e1882),(715,p 0x172d6a26421034910830e1882)] [])
theorem t1666_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,4,0,0,3,0] [] [] t1666 = true := by
  decide +kernel
def t1665 : CertTree := (.dual 10000 [(139,p 0xb96b5175cb41c990628f1883162882),(139,p 0xb96b5175cb41c890628f1883162882),(416,p 0xb96b5175cb41c890628d1883162882),(695,p 0xb96b5174c841c78e628b14830e1882),(417,p 0x172d6a2a890838f18c50e1882),(416,p 0x5ad6)] [])
theorem t1665_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,4,0,0,3,0] [] [] t1665 = true := by
  decide +kernel
def t1664 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c9a239481ca3162882),(581,p 0xb96b5175cb41c9a2394818a3162882),(39,p 0xb96b5175ca41c8a2394818a3162882),(194,p 0xb96b51754941c89e294814a3122082),(775,p 0x172d6a2e890838f18a50e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1664_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,4,0,0,3,0] [] [] t1664 = true := by
  decide +kernel
def t1663 : CertTree := (.dual 10000 [(714,p 0xb96b5175cb41caa278a41852082902),(715,p 0x5cb5a8ba2420e3cf2c420c2104),(4285,p 0x5ad6)] [])
theorem t1663_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,4,0,0,3,0] [] [] t1663 = true := by
  decide +kernel
def t1662 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t1662_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,0,3,0] [5] [] t1662 = true := by
  decide +kernel
def t1661 : CertTree := (.branch false t4723 [(1,t4724),(3,t4725),(4,t4726),(6,t4727),(7,t4728),(8,t4729)])
theorem t1661_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,0,3,5] [] [] t1661 = true := by
  dsimp only [t1661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4723_ok,t4724_ok,t4725_ok,t4726_ok,t4727_ok,t4728_ok,t4729_ok]
  decide +kernel
def t1660 : CertTree := (.dual 10001 [(59,p 0xb96b50b5a4bae49cc44f1c83162882),(353,p 0xb96b50b5a4bae49cc3cf1883162882),(117,p 0xb96b50b5a4baa49cc3cf1883122082),(59,p 0xb96b50b5a4ba639cc3cd1883122082),(530,p 0xb96b50b5a4aa639cc3cb14830e1882),(882,p 0xb96b50b5a499e39cc34910830e1882)] [])
theorem t1660_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,5,3,0] [] [] t1660 = true := by
  decide +kernel
def t1659 : CertTree := (.dual 10001 [(769,p 0xb96b5172d282641cc44d1883122082),(385,p 0xb96b5172d282641cc3cd1483122082),(577,p 0xb96b51525282241cc34910830e1882),(192,p 0x5cb5a84a5218a50e1882),(962,p 0x5ad6)] [])
theorem t1659_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,5,0,3,0] [] [] t1659 = true := by
  decide +kernel
def t1658 : CertTree := (.dual 10002 [(357,p 0xb96b5175cb41c520c44f1c83162882),(429,p 0xb96b5175ca41c4a0c3cd1883122082),(71,p 0xb96b51754941c420c3c910830e1882),(357,p 0x5cb5a8ba2420e3c910830e1882),(715,p 0x172d6a26421034910830e1882)] [])
theorem t1658_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,5,0,0,3,0] [] [] t1658 = true := by
  decide +kernel
def t1657 : CertTree := (.dual 10000 [(550,p 0xb96b5175d728e612728f1c831a3082),(207,p 0xb96b5175d320e610728d1883162882),(137,p 0x172d6a2e99e39cc10840e1882),(92,p 0x5cb5a8aa639ce10840e1882),(253,p 0x2e5ad45531ce70e1882),(137,p 0x2e5ad45511ce70e1882),(92,p 0x2e5ad44d11ce70e1882)] [])
theorem t1657_ok : checkTreeNode 12 85 6 [1,0,2,0,5,4,0,0,0,3,0] [] [] t1657 = true := by
  decide +kernel
def t1656 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t1656_ok : checkTreeNode 12 85 6 [1,0,2,5,0,4,0,0,0,3,0] [] [] t1656 = true := by
  decide +kernel
def t1655 : CertTree := (.dual 10 [(1,p 0xb96b5175d320e61e68a41842082102),(1,p 0xb96b5174511ce61a2908),(1,p 0xb96b5111ce7162108),(1,p 0x5ad6)] [])
theorem t1655_ok : checkTreeNode 12 85 6 [1,5,2,0,0,4,0,0,0,3,0] [] [] t1655 = true := by
  decide +kernel
def t1654 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1654_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,0,3,0] [5] [] t1654 = true := by
  decide +kernel
def t1653 : CertTree := (.branch false t4716 [(1,t4717),(3,t4718),(5,t4719),(6,t4720),(7,t4721),(8,t4722)])
theorem t1653_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,0,3,5] [] [] t1653 = true := by
  dsimp only [t1653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4716_ok,t4717_ok,t4718_ok,t4719_ok,t4720_ok,t4721_ok,t4722_ok]
  decide +kernel
def t1652 : CertTree := (.dual 10000 [(323,p 0xb96b50b5a4bae890628d1883162882),(322,p 0xb96b50b5a4baa890628d1883162082),(323,p 0xb96b50b5a4aa288e628b14830e1882),(645,p 0xb96b50b5a49a278e628b14830e1882),(322,p 0xb96b5113cd18c50e1882)] [])
theorem t1652_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,5,3,0] [] [] t1652 = true := by
  decide +kernel
def t1651 : CertTree := (.dual 20 [(2,p 0xb96b5172d282e990628d1883162882),(1,p 0xb96b50d18c50e1882),(2,p 0x5ad6)] [])
theorem t1651_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,5,0,3,0] [] [] t1651 = true := by
  decide +kernel
def t1650 : CertTree := (.dual 10000 [(139,p 0xb96b5175cb41c990628f1883162882),(139,p 0xb96b5175cb41c890628f1883162882),(416,p 0xb96b5175cb41c890628d1883162882),(695,p 0xb96b5174c841c78e628b14830e1882),(417,p 0x172d6a2a890838f18c50e1882),(416,p 0x5ad6)] [])
theorem t1650_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,5,0,0,3,0] [] [] t1650 = true := by
  decide +kernel
def t1649 : CertTree := (.dual 10000 [(550,p 0xb96b5175d728e612728f1c831a3082),(207,p 0xb96b5175d320e610728d1883162882),(137,p 0x172d6a2e99e39cc10840e1882),(92,p 0x5cb5a8aa639ce10840e1882),(253,p 0x2e5ad45531ce70e1882),(137,p 0x2e5ad45511ce70e1882),(92,p 0x2e5ad44d11ce70e1882)] [])
theorem t1649_ok : checkTreeNode 12 85 6 [1,0,2,0,4,5,0,0,0,3,0] [] [] t1649 = true := by
  decide +kernel
def t1648 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1648_ok : checkTreeNode 12 85 6 [1,0,2,5,4,0,0,0,0,3,0] [] [] t1648 = true := by
  decide +kernel
def t1647 : CertTree := (.dual 10 [(1,p 0xb96b5175d344731468a41842082102),(1,p 0xb96b5174513c63142908),(1,p 0xb96b5113c63182108),(1,p 0x5ad6)] [])
theorem t1647_ok : checkTreeNode 12 85 6 [1,5,2,0,4,0,0,0,0,3,0] [] [] t1647 = true := by
  decide +kernel
def t1646 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1646_ok : checkTreeNode 12 85 6 [1,0,2,0,4,0,0,0,0,3,0] [5] [] t1646 = true := by
  decide +kernel
def t431 : CertTree := (.branch false t1662 [(1,t1663),(3,t1664),(4,t1665),(5,t1666),(7,t1667),(8,t1668),(10,t1669)])
theorem t431_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,4,0,0,3,0] [] [] t431 = true := by
  dsimp only [t431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1662_ok,t1663_ok,t1664_ok,t1665_ok,t1666_ok,t1667_ok,t1668_ok,t1669_ok]
  decide +kernel
def t430 : CertTree := (.branch false t1654 [(1,t1655),(3,t1656),(4,t1657),(6,t1658),(7,t1659),(8,t1660),(10,t1661)])
theorem t430_ok : checkTreeNode 12 85 5 [1,0,2,0,0,4,0,0,0,3,0] [] [] t430 = true := by
  dsimp only [t430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1654_ok,t1655_ok,t1656_ok,t1657_ok,t1658_ok,t1659_ok,t1660_ok,t1661_ok]
  decide +kernel
def t429 : CertTree := (.branch false t1646 [(1,t1647),(3,t1648),(5,t1649),(6,t1650),(7,t1651),(8,t1652),(10,t1653)])
theorem t429_ok : checkTreeNode 12 85 5 [1,0,2,0,4,0,0,0,0,3,0] [] [] t429 = true := by
  dsimp only [t429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1646_ok,t1647_ok,t1648_ok,t1649_ok,t1650_ok,t1651_ok,t1652_ok,t1653_ok]
  decide +kernel
def t428 : CertTree := (.dual 10001 [(60,p 0x172d6a2eba689e39481ca3162882),(181,p 0x172d6a2eba689e39481ca3122082),(964,p 0x172d6a2eba689e314814a3122082),(60,p 0x172d6a2eaa689e314814a3122082),(181,p 0x172d6a2e9a289e314814a3122082),(120,p 0xb96b5174513cd14a4122082),(121,p 0x2e5ad44d144f14a50e1882)] [])
theorem t428_ok : checkTreeNode 12 85 5 [1,0,2,4,0,0,0,0,0,3,0] [] [] t428 = true := by
  decide +kernel
def t427 : CertTree := (.dual 40 [(2,p 0x172d6a2eba689e68a41852082902),(1,p 0x172d6a2eba689e68a41842082102),(3,p 0x172d6a2e9a289e58841842082102),(1,p 0x5cb5a89a689e314a),(4,p 0x5cb5a89a279a294a)] [])
theorem t427_ok : checkTreeNode 12 85 5 [1,4,2,0,0,0,0,0,0,3,0] [] [] t427 = true := by
  decide +kernel
def t426 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f1883162882),(1,p 0x2e5ad45d74d13cd1483122082),(2,p 0x2e5ad45d74513cd1083122082),(3,p 0xb96b5174513cd14840e1882),(1,p 0x2e5ad444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t426_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,0,3,0] [4] [] t426 = true := by
  decide +kernel
def t372 : CertTree := (.dual 40 [(2,p 0x2ebaeba689e68a41852082902),(1,p 0x2ebaeba689e68a41842082102),(3,p 0x2ebae9a289e58841842082102),(1,p 0xbae9a689e314a),(4,p 0xbae9a279a294a)] [])
theorem t372_ok : checkTreeNode 12 85 5 [1,2,4,0,0,0,0,0,0,0,0] [] [] t372 = true := by
  decide +kernel
def t371 : CertTree := (.dual 48 [(2,p 0x5d75d75d344f34518828c2),(1,p 0x5d75d74d13cd2c418820c2),(2,p 0x5d75d74513cd24418820c2),(3,p 0x5d75d144f34b1c318818c2),(1,p 0x5cb52889e6962108),(15,p 0x5ad6)] [])
theorem t371_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,0,0,0,0,0] [4] [] t371 = true := by
  decide +kernel
def t369 : CertTree := (.dual 5 [(1,p 0x2e5ad45d544839879a4883107),(2,p 0x16b583)] [])
theorem t369_ok : checkTreeNode 12 85 4 [0,2,0,0,0,1,0,0,0,3,0] [] [] t369 = true := by
  decide +kernel
def t368 : CertTree := (.dual 10001 [(127,p 0x2eb96a4975cb398aa678e310f),(126,p 0x2eb96a4975cb39899e68c310d),(253,p 0x2eb96a4974c839879a5883109),(633,p 0x2eb96a49744839879a4883109),(507,p 0x2eb96a4913c73986923863105),(3417,p 0x16b583)] [])
theorem t368_ok : checkTreeNode 12 85 4 [0,2,0,0,0,1,0,0,3,0,0] [] [] t368 = true := by
  decide +kernel
def t367 : CertTree := (.dual 10000 [(30,p 0x2ebae5a505cb398ba28903111),(149,p 0x2ebae5a505cb398ba268c310d),(29,p 0x2ebae5a505cb398aa268c310d),(1151,p 0x2ebae5a5044839879a4883109),(139,p 0x5cb52889073062943863107),(139,p 0x172d4a0c5285),(3393,p 0x16b583)] [])
theorem t367_ok : checkTreeNode 12 85 4 [0,2,0,0,0,1,0,3,0,0,0] [] [] t367 = true := by
  decide +kernel
def t366 : CertTree := (.dual 10006 [(148,p 0x2ebaeb96838b418aa678e310f),(25,p 0x2ebaeb96838b4188a278e310f),(378,p 0x2ebaeb96838b41889e68c3109),(238,p 0x2ebae89083884187964883107),(345,p 0x2ebaa89083884187924883107),(238,p 0x175d544841c6923863107),(534,p 0x5d72929084205),(3747,p 0x16b583)] [])
theorem t366_ok : checkTreeNode 12 85 4 [0,2,0,0,0,1,3,0,0,0,0] [] [] t366 = true := by
  decide +kernel
def t365 : CertTree := (.dual 10003 [(349,p 0x2ebaebae59cc2ce52268c310d),(297,p 0x2ebaeba241cc20e51a68c310d),(78,p 0x2ebaeba239cc1ce51a3863107),(658,p 0x175d74511ce6163863107),(13,p 0x5d75484203863107),(259,p 0xbaea908405),(13,p 0x172d4a108405),(3333,p 0x16b583)] [])
theorem t365_ok : checkTreeNode 12 85 4 [0,2,0,0,3,1,0,0,0,0,0] [] [] t365 = true := by
  decide +kernel
def t364 : CertTree := (.dual 10000 [(306,p 0x2ebaebae59cc44829078c310d),(102,p 0x2ebaeba641cc3c729068a3109),(816,p 0x2ebaeba241cc3c62904883109),(103,p 0xbaeba278e730d18a4083185),(408,p 0x5d725290e7385),(153,p 0xb94a505),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t364_ok : checkTreeNode 12 85 4 [0,2,0,3,0,1,0,0,0,0,0] [] [] t364 = true := by
  decide +kernel
def t363 : CertTree := (.dual 10000 [(769,p 0x2ebaeba641cc44d1883084109),(385,p 0x2ebaeba241cc3cd1083084109),(384,p 0x175d745120e61e4884187),(385,p 0x175d744f1ce61a4884187),(3077,p 0x16b583)] [])
theorem t363_ok : checkTreeNode 12 85 4 [0,2,3,0,0,1,0,0,0,0,0] [] [] t363 = true := by
  decide +kernel
end Pure12L85
