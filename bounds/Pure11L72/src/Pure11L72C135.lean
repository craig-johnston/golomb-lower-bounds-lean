import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226428 : CertTree := (.conflictDup 0 3 6 8)
theorem t226428_ok : checkTreeNode 11 72 16 [1,13,3,7,12,8,15,2,4,5] [] [] t226428 = true := by
  decide +kernel
def t226427 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226427_ok : checkTreeNode 11 72 16 [1,13,3,7,12,8,0,2,4,5] [15] [] t226427 = true := by
  decide +kernel
def t221617 : CertTree := (.branch false t226427 [(6,t226428)])
theorem t221617_ok : checkTreeNode 11 72 15 [1,13,3,7,12,8,0,2,4,5] [] [] t221617 = true := by
  dsimp only [t221617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226427_ok,t226428_ok]
  decide +kernel
def t210577 : CertTree := (.conflictDup 3 5 6 9)
theorem t210577_ok : checkTreeNode 11 72 14 [1,0,3,7,12,8,13,2,4,5] [] [] t210577 = true := by
  decide +kernel
def t210576 : CertTree := (.advance 0 2 t221617)
theorem t210576_ok : checkTreeNode 11 72 14 [1,13,3,7,12,8,0,2,4,5] [] [] t210576 = true := by
  dsimp only [t210576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221617_ok]
  decide +kernel
def t210575 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210575_ok : checkTreeNode 11 72 14 [1,0,3,7,12,8,0,2,4,5] [13] [] t210575 = true := by
  decide +kernel
def t189120 : CertTree := (.conflictDup 3 5 6 9)
theorem t189120_ok : checkTreeNode 11 72 13 [1,0,3,10,8,7,12,2,4,5] [] [] t189120 = true := by
  decide +kernel
def t189119 : CertTree := (.conflictDup 1 3 4 6)
theorem t189119_ok : checkTreeNode 11 72 13 [1,12,3,10,8,7,0,2,4,5] [] [] t189119 = true := by
  decide +kernel
def t189118 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189118_ok : checkTreeNode 11 72 13 [1,0,3,10,8,7,0,2,4,5] [12] [] t189118 = true := by
  decide +kernel
def t189117 : CertTree := (.conflictDup 2 5 5 7)
theorem t189117_ok : checkTreeNode 11 72 13 [1,0,3,10,7,8,12,2,4,5] [] [] t189117 = true := by
  decide +kernel
def t189116 : CertTree := (.conflictDup 1 3 4 6)
theorem t189116_ok : checkTreeNode 11 72 13 [1,12,3,10,7,8,0,2,4,5] [] [] t189116 = true := by
  decide +kernel
def t189115 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189115_ok : checkTreeNode 11 72 13 [1,0,3,10,7,8,0,2,4,5] [12] [] t189115 = true := by
  decide +kernel
def t189114 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t189114_ok : checkTreeNode 11 72 13 [1,0,3,7,0,8,12,2,4,5] [] [] t189114 = true := by
  decide +kernel
def t189113 : CertTree := (.branch false t210575 [(1,t210576),(6,t210577)])
theorem t189113_ok : checkTreeNode 11 72 13 [1,0,3,7,12,8,0,2,4,5] [] [] t189113 = true := by
  dsimp only [t189113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210575_ok,t210576_ok,t210577_ok]
  decide +kernel
def t189112 : CertTree := (.dual 10002 [(417,p 0x2a49cc3462903146),(625,p 0x2a41cc3452902946),(833,p 0x49ce3452902946),(417,p 0x839c314a),(833,p 0x294a)] [])
theorem t189112_ok : checkTreeNode 11 72 13 [1,12,3,7,0,8,0,2,4,5] [] [] t189112 = true := by
  decide +kernel
def t189111 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t189111_ok : checkTreeNode 11 72 13 [1,0,3,7,0,8,0,2,4,5] [12] [] t189111 = true := by
  decide +kernel
def t158895 : CertTree := (.branch false t189118 [(1,t189119),(6,t189120)])
theorem t158895_ok : checkTreeNode 11 72 12 [1,0,3,10,8,7,0,2,4,5] [] [] t158895 = true := by
  dsimp only [t158895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189118_ok,t189119_ok,t189120_ok]
  decide +kernel
def t158894 : CertTree := (.branch false t189115 [(1,t189116),(6,t189117)])
theorem t158894_ok : checkTreeNode 11 72 12 [1,0,3,10,7,8,0,2,4,5] [] [] t158894 = true := by
  dsimp only [t158894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189115_ok,t189116_ok,t189117_ok]
  decide +kernel
def t158893 : CertTree := (.branch false t189111 [(1,t189112),(4,t189113),(6,t189114)])
theorem t158893_ok : checkTreeNode 11 72 12 [1,0,3,7,0,8,0,2,4,5] [] [] t158893 = true := by
  dsimp only [t158893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189111_ok,t189112_ok,t189113_ok,t189114_ok]
  decide +kernel
def t122171 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122171_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,10,2,4,5] [] [] t122171 = true := by
  decide +kernel
def t122170 : CertTree := (.advance 7 10 t158895)
theorem t122170_ok : checkTreeNode 11 72 11 [1,0,3,10,8,7,0,2,4,5] [] [] t122170 = true := by
  dsimp only [t122170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158895_ok]
  decide +kernel
def t122169 : CertTree := (.conflictDup 0 2 7 10)
theorem t122169_ok : checkTreeNode 11 72 11 [1,10,3,0,8,7,0,2,4,5] [] [] t122169 = true := by
  decide +kernel
def t122168 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122168_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,0,2,4,5] [10] [] t122168 = true := by
  decide +kernel
def t122167 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t122167_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,10,2,4,5] [] [] t122167 = true := by
  decide +kernel
def t122166 : CertTree := (.advance 7 10 t158894)
theorem t122166_ok : checkTreeNode 11 72 11 [1,0,3,10,7,8,0,2,4,5] [] [] t122166 = true := by
  dsimp only [t122166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158894_ok]
  decide +kernel
def t122165 : CertTree := (.conflictDup 0 2 7 10)
theorem t122165_ok : checkTreeNode 11 72 11 [1,10,3,0,7,8,0,2,4,5] [] [] t122165 = true := by
  decide +kernel
def t122164 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122164_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,0,2,4,5] [10] [] t122164 = true := by
  decide +kernel
def t122163 : CertTree := (.advance 7 10 t158893)
theorem t122163_ok : checkTreeNode 11 72 11 [1,0,3,7,0,8,0,2,4,5] [] [] t122163 = true := by
  dsimp only [t122163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158893_ok]
  decide +kernel
def t83496 : CertTree := (.branch false t122168 [(1,t122169),(3,t122170),(6,t122171)])
theorem t83496_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,0,2,4,5] [] [] t83496 = true := by
  dsimp only [t83496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122168_ok,t122169_ok,t122170_ok,t122171_ok]
  decide +kernel
def t83495 : CertTree := (.branch false t122164 [(1,t122165),(3,t122166),(6,t122167)])
theorem t83495_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,0,2,4,5] [] [] t83495 = true := by
  dsimp only [t83495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122164_ok,t122165_ok,t122166_ok,t122167_ok]
  decide +kernel
def t83494 : CertTree := (.advance 2 4 t122163)
theorem t83494_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,0,2,4,5] [] [] t83494 = true := by
  dsimp only [t83494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122163_ok]
  decide +kernel
def t49399 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t49399_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,8,2,4,5] [] [] t49399 = true := by
  decide +kernel
def t49398 : CertTree := (.advance 8 10 t83496)
theorem t49398_ok : checkTreeNode 11 72 9 [1,0,3,0,8,7,0,2,4,5] [] [] t49398 = true := by
  dsimp only [t49398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83496_ok]
  decide +kernel
def t49397 : CertTree := (.conflictDup 2 4 7 10)
theorem t49397_ok : checkTreeNode 11 72 9 [1,0,3,8,0,7,0,2,4,5] [] [] t49397 = true := by
  decide +kernel
def t49396 : CertTree := (.conflictDup 0 2 8 10)
theorem t49396_ok : checkTreeNode 11 72 9 [1,8,3,0,0,7,0,2,4,5] [] [] t49396 = true := by
  decide +kernel
def t49395 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49395_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,0,2,4,5] [8] [] t49395 = true := by
  decide +kernel
def t49394 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49394_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,8,2,4,5] [] [] t49394 = true := by
  decide +kernel
def t49393 : CertTree := (.advance 8 10 t83495)
theorem t49393_ok : checkTreeNode 11 72 9 [1,0,3,0,7,8,0,2,4,5] [] [] t49393 = true := by
  dsimp only [t49393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83495_ok]
  decide +kernel
def t49392 : CertTree := (.conflictDup 2 4 7 10)
theorem t49392_ok : checkTreeNode 11 72 9 [1,0,3,8,7,0,0,2,4,5] [] [] t49392 = true := by
  decide +kernel
def t49391 : CertTree := (.conflictDup 0 2 8 10)
theorem t49391_ok : checkTreeNode 11 72 9 [1,8,3,0,7,0,0,2,4,5] [] [] t49391 = true := by
  decide +kernel
def t49390 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49390_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,0,2,4,5] [8] [] t49390 = true := by
  decide +kernel
def t49389 : CertTree := (.conflictDup 2 4 6 8)
theorem t49389_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,8,2,4,5] [] [] t49389 = true := by
  decide +kernel
def t49388 : CertTree := (.advance 8 10 t83494)
theorem t49388_ok : checkTreeNode 11 72 9 [1,0,3,7,0,8,0,2,4,5] [] [] t49388 = true := by
  dsimp only [t49388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83494_ok]
  decide +kernel
def t49387 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t49387_ok : checkTreeNode 11 72 9 [1,0,3,7,8,0,0,2,4,5] [] [] t49387 = true := by
  decide +kernel
def t49386 : CertTree := (.conflictDup 0 2 8 10)
theorem t49386_ok : checkTreeNode 11 72 9 [1,8,3,7,0,0,0,2,4,5] [] [] t49386 = true := by
  decide +kernel
def t49385 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t49385_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,0,2,4,5] [8] [] t49385 = true := by
  decide +kernel
def t49384 : CertTree := (.conflictDup 5 7 7 10)
theorem t49384_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,8,2,4,7] [] [] t49384 = true := by
  decide +kernel
def t49383 : CertTree := (.conflictDup 4 6 7 10)
theorem t49383_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,0,2,4,7] [] [] t49383 = true := by
  decide +kernel
def t49382 : CertTree := (.conflictDup 2 4 8 10)
theorem t49382_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,0,2,4,7] [] [] t49382 = true := by
  decide +kernel
def t49381 : CertTree := (.conflictDup 1 3 8 10)
theorem t49381_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,0,2,4,7] [] [] t49381 = true := by
  decide +kernel
def t49380 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49380_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,0,2,4,7] [8] [] t49380 = true := by
  decide +kernel
def t49379 : CertTree := (.conflictDup 4 6 8 10)
theorem t49379_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,2,4,8] [] [] t49379 = true := by
  decide +kernel
def t49378 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49378_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,8,2,4,0] [] [] t49378 = true := by
  decide +kernel
def t49377 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49377_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,0,2,4,0] [] [] t49377 = true := by
  decide +kernel
def t49376 : CertTree := (.conflictDup 0 3 4 6)
theorem t49376_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,0,2,4,0] [] [] t49376 = true := by
  decide +kernel
def t49375 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49375_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,2,4,0] [8] [] t49375 = true := by
  decide +kernel
def t49374 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49374_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,8,2,4,7] [] [] t49374 = true := by
  decide +kernel
def t49373 : CertTree := (.conflictDup 4 6 7 10)
theorem t49373_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,0,2,4,7] [] [] t49373 = true := by
  decide +kernel
def t49372 : CertTree := (.conflictDup 2 4 8 10)
theorem t49372_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,0,2,4,7] [] [] t49372 = true := by
  decide +kernel
def t49371 : CertTree := (.conflictDup 1 3 8 10)
theorem t49371_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,0,2,4,7] [] [] t49371 = true := by
  decide +kernel
def t49370 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49370_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,0,2,4,7] [8] [] t49370 = true := by
  decide +kernel
def t49369 : CertTree := (.conflictDup 4 6 8 10)
theorem t49369_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,2,4,8] [] [] t49369 = true := by
  decide +kernel
def t49368 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49368_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,8,2,4,0] [] [] t49368 = true := by
  decide +kernel
def t49367 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49367_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,0,2,4,0] [] [] t49367 = true := by
  decide +kernel
def t49366 : CertTree := (.conflictDup 0 3 4 6)
theorem t49366_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,0,2,4,0] [] [] t49366 = true := by
  decide +kernel
def t49365 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49365_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,2,4,0] [8] [] t49365 = true := by
  decide +kernel
def t25055 : CertTree := (.conflictDup 6 8 8 10)
theorem t25055_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,7,2,4,5] [] [] t25055 = true := by
  decide +kernel
def t25054 : CertTree := (.branch false t49395 [(1,t49396),(3,t49397),(4,t49398),(6,t49399)])
theorem t25054_ok : checkTreeNode 11 72 8 [1,0,3,0,0,7,0,2,4,5] [] [] t25054 = true := by
  dsimp only [t25054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49395_ok,t49396_ok,t49397_ok,t49398_ok,t49399_ok]
  decide +kernel
def t25053 : CertTree := (.branch false t49390 [(1,t49391),(3,t49392),(5,t49393),(6,t49394)])
theorem t25053_ok : checkTreeNode 11 72 8 [1,0,3,0,7,0,0,2,4,5] [] [] t25053 = true := by
  dsimp only [t25053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49390_ok,t49391_ok,t49392_ok,t49393_ok,t49394_ok]
  decide +kernel
def t25052 : CertTree := (.branch false t49385 [(1,t49386),(4,t49387),(5,t49388),(6,t49389)])
theorem t25052_ok : checkTreeNode 11 72 8 [1,0,3,7,0,0,0,2,4,5] [] [] t25052 = true := by
  dsimp only [t25052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49385_ok,t49386_ok,t49387_ok,t49388_ok,t49389_ok]
  decide +kernel
def t25051 : CertTree := (.conflictDup 0 3 7 10)
theorem t25051_ok : checkTreeNode 11 72 8 [1,7,3,0,0,0,0,2,4,5] [] [] t25051 = true := by
  decide +kernel
def t25050 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t25050_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,0,2,4,5] [7] [] t25050 = true := by
  decide +kernel
def t25049 : CertTree := (.branch false t49380 [(1,t49381),(3,t49382),(4,t49383),(6,t49384)])
theorem t25049_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,2,4,7] [] [] t25049 = true := by
  dsimp only [t25049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49380_ok,t49381_ok,t49382_ok,t49383_ok,t49384_ok]
  decide +kernel
def t25048 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t25048_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,2,4,0] [] [] t25048 = true := by
  decide +kernel
def t25047 : CertTree := (.branch false t49375 [(1,t49376),(3,t49377),(6,t49378),(9,t49379)])
theorem t25047_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,2,4,0] [] [] t25047 = true := by
  dsimp only [t25047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49375_ok,t49376_ok,t49377_ok,t49378_ok,t49379_ok]
  decide +kernel
def t25046 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25046_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,2,4,0] [] [] t25046 = true := by
  decide +kernel
def t25045 : CertTree := (.dual 10000 [(1111,p 0x15294914a41320e61a58841842082102),(2222,p 0x2a529220e71a2108),(2223,p 0x294a162108)] [])
theorem t25045_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,2,4,0] [] [] t25045 = true := by
  decide +kernel
def t25044 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t25044_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,2,4,0] [7] [] t25044 = true := by
  decide +kernel
def t25043 : CertTree := (.branch false t49370 [(1,t49371),(3,t49372),(5,t49373),(6,t49374)])
theorem t25043_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,2,4,7] [] [] t25043 = true := by
  dsimp only [t25043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49370_ok,t49371_ok,t49372_ok,t49373_ok,t49374_ok]
  decide +kernel
def t25042 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t25042_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,2,4,0] [] [] t25042 = true := by
  decide +kernel
def t25041 : CertTree := (.branch false t49365 [(1,t49366),(3,t49367),(6,t49368),(9,t49369)])
theorem t25041_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,2,4,0] [] [] t25041 = true := by
  dsimp only [t25041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49365_ok,t49366_ok,t49367_ok,t49368_ok,t49369_ok]
  decide +kernel
def t25040 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t25040_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,2,4,0] [] [] t25040 = true := by
  decide +kernel
def t25039 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25039_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,2,4,0] [] [] t25039 = true := by
  decide +kernel
def t25038 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t25038_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,2,4,0] [7] [] t25038 = true := by
  decide +kernel
def t10098 : CertTree := (.branch false t25050 [(1,t25051),(3,t25052),(4,t25053),(5,t25054),(6,t25055)])
theorem t10098_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,2,4,5] [] [] t10098 = true := by
  dsimp only [t10098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25050_ok,t25051_ok,t25052_ok,t25053_ok,t25054_ok,t25055_ok]
  decide +kernel
def t10097 : CertTree := (.branch false t25044 [(1,t25045),(3,t25046),(4,t25047),(6,t25048),(9,t25049)])
theorem t10097_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,2,4,0] [] [] t10097 = true := by
  dsimp only [t10097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25044_ok,t25045_ok,t25046_ok,t25047_ok,t25048_ok,t25049_ok]
  decide +kernel
def t10096 : CertTree := (.branch false t25038 [(1,t25039),(3,t25040),(5,t25041),(6,t25042),(9,t25043)])
theorem t10096_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,2,4,0] [] [] t10096 = true := by
  dsimp only [t10096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25038_ok,t25039_ok,t25040_ok,t25041_ok,t25042_ok,t25043_ok]
  decide +kernel
def t3132 : CertTree := (.advance 7 9 t10098)
theorem t3132_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,2,4,5] [] [] t3132 = true := by
  dsimp only [t3132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10098_ok]
  decide +kernel
def t3131 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f1883162882),(2,p 0x2a5292294814a3913cd1483122082),(2,p 0x54a52452903cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t3131_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,2,4,0] [] [] t3131 = true := by
  decide +kernel
def t3130 : CertTree := (.advance 7 9 t10097)
theorem t3130_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,2,4,0] [] [] t3130 = true := by
  dsimp only [t3130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10097_ok]
  decide +kernel
def t3129 : CertTree := (.advance 7 9 t10096)
theorem t3129_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,2,4,0] [] [] t3129 = true := by
  dsimp only [t3129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10096_ok]
  decide +kernel
def t3128 : CertTree := (.dual 10002 [(833,p 0x2a529229482a89e314818a3122082),(834,p 0x2a529229482689a314814a3122082),(416,p 0x5294)] [])
theorem t3128_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,2,4,0] [] [] t3128 = true := by
  decide +kernel
def t3127 : CertTree := (.conflictDup 0 2 7 9)
theorem t3127_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,2,4,0] [] [] t3127 = true := by
  decide +kernel
def t3126 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t3126_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,2,4,0] [5] [] t3126 = true := by
  decide +kernel
def t683 : CertTree := (.branch false t3126 [(1,t3127),(3,t3128),(4,t3129),(5,t3130),(6,t3131),(9,t3132)])
theorem t683_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,2,4,0] [] [] t683 = true := by
  dsimp only [t683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3126_ok,t3127_ok,t3128_ok,t3129_ok,t3130_ok,t3131_ok,t3132_ok]
  decide +kernel
end Pure11L72
