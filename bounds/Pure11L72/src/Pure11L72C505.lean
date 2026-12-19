import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227155 : CertTree := (.conflictDup 1 3 7 9)
theorem t227155_ok : checkTreeNode 11 72 16 [1,6,15,4,5,3,14,10,11,2] [] [] t227155 = true := by
  decide +kernel
def t227154 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227154_ok : checkTreeNode 11 72 16 [1,6,0,4,5,3,14,10,11,2] [15] [] t227154 = true := by
  decide +kernel
def t223238 : CertTree := (.branch false t227154 [(2,t227155)])
theorem t223238_ok : checkTreeNode 11 72 15 [1,6,0,4,5,3,14,10,11,2] [] [] t223238 = true := by
  dsimp only [t223238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227154_ok,t227155_ok]
  decide +kernel
def t223237 : CertTree := (.conflictDup 2 5 7 10)
theorem t223237_ok : checkTreeNode 11 72 15 [1,6,14,4,5,3,0,10,11,2] [] [] t223237 = true := by
  decide +kernel
def t223236 : CertTree := (.dual 1 [] [])
theorem t223236_ok : checkTreeNode 11 72 15 [1,6,0,4,5,3,0,10,11,2] [14] [] t223236 = true := by
  decide +kernel
def t213976 : CertTree := (.conflictDup 0 4 7 10)
theorem t213976_ok : checkTreeNode 11 72 14 [1,11,6,4,0,3,5,13,7,2] [] [] t213976 = true := by
  decide +kernel
def t213975 : CertTree := (.conflictDup 1 4 4 7)
theorem t213975_ok : checkTreeNode 11 72 14 [1,11,6,4,13,3,5,0,7,2] [] [] t213975 = true := by
  decide +kernel
def t213974 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213974_ok : checkTreeNode 11 72 14 [1,11,6,4,0,3,5,0,7,2] [13] [] t213974 = true := by
  decide +kernel
def t213973 : CertTree := (.branch false t223236 [(2,t223237),(6,t223238)])
theorem t213973_ok : checkTreeNode 11 72 14 [1,6,0,4,5,3,0,10,11,2] [] [] t213973 = true := by
  dsimp only [t213973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223236_ok,t223237_ok,t223238_ok]
  decide +kernel
def t213972 : CertTree := (.conflictDup 3 7 7 9)
theorem t213972_ok : checkTreeNode 11 72 14 [1,6,0,4,5,3,11,10,13,2] [] [] t213972 = true := by
  decide +kernel
def t213971 : CertTree := (.conflictDup 0 4 5 8)
theorem t213971_ok : checkTreeNode 11 72 14 [1,6,13,4,5,3,11,10,0,2] [] [] t213971 = true := by
  decide +kernel
def t213970 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t213970_ok : checkTreeNode 11 72 14 [1,6,0,4,5,3,11,10,0,2] [13] [] t213970 = true := by
  decide +kernel
def t213969 : CertTree := (.conflictDup 0 4 7 10)
theorem t213969_ok : checkTreeNode 11 72 14 [1,11,5,4,0,3,7,13,6,2] [] [] t213969 = true := by
  decide +kernel
def t213968 : CertTree := (.conflictDup 1 3 4 6)
theorem t213968_ok : checkTreeNode 11 72 14 [1,11,5,4,13,3,7,0,6,2] [] [] t213968 = true := by
  decide +kernel
def t213967 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213967_ok : checkTreeNode 11 72 14 [1,11,5,4,0,3,7,0,6,2] [13] [] t213967 = true := by
  decide +kernel
def t213966 : CertTree := (.conflictDup 2 5 5 7)
theorem t213966_ok : checkTreeNode 11 72 14 [1,0,5,4,7,3,13,12,6,2] [] [] t213966 = true := by
  decide +kernel
def t213965 : CertTree := (.conflictDup 1 3 7 9)
theorem t213965_ok : checkTreeNode 11 72 14 [1,13,5,4,7,3,0,12,6,2] [] [] t213965 = true := by
  decide +kernel
def t213964 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t213964_ok : checkTreeNode 11 72 14 [1,0,5,4,7,3,0,12,6,2] [13] [] t213964 = true := by
  decide +kernel
def t195432 : CertTree := (.conflictDup 5 7 8 10)
theorem t195432_ok : checkTreeNode 11 72 13 [1,7,0,4,6,3,11,5,12,2] [] [] t195432 = true := by
  decide +kernel
def t195431 : CertTree := (.conflictDup 2 4 6 8)
theorem t195431_ok : checkTreeNode 11 72 13 [1,7,12,4,6,3,11,5,0,2] [] [] t195431 = true := by
  decide +kernel
def t195430 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195430_ok : checkTreeNode 11 72 13 [1,7,0,4,6,3,11,5,0,2] [12] [] t195430 = true := by
  decide +kernel
def t195429 : CertTree := (.conflictDup 0 3 7 10)
theorem t195429_ok : checkTreeNode 11 72 13 [1,7,11,4,6,3,0,5,12,2] [] [] t195429 = true := by
  decide +kernel
def t195428 : CertTree := (.conflictDup 2 4 5 7)
theorem t195428_ok : checkTreeNode 11 72 13 [1,7,11,4,6,3,12,5,0,2] [] [] t195428 = true := by
  decide +kernel
def t195427 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t195427_ok : checkTreeNode 11 72 13 [1,7,11,4,6,3,0,5,0,2] [12] [] t195427 = true := by
  decide +kernel
def t195426 : CertTree := (.conflictDup 4 7 7 10)
theorem t195426_ok : checkTreeNode 11 72 13 [1,0,6,4,12,3,5,11,7,2] [] [] t195426 = true := by
  decide +kernel
def t195425 : CertTree := (.conflictDup 1 3 7 9)
theorem t195425_ok : checkTreeNode 11 72 13 [1,12,6,4,0,3,5,11,7,2] [] [] t195425 = true := by
  decide +kernel
def t195424 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195424_ok : checkTreeNode 11 72 13 [1,0,6,4,0,3,5,11,7,2] [12] [] t195424 = true := by
  decide +kernel
def t195423 : CertTree := (.conflictDup 2 5 7 10)
theorem t195423_ok : checkTreeNode 11 72 13 [1,0,6,4,11,3,5,12,7,2] [] [] t195423 = true := by
  decide +kernel
def t195422 : CertTree := (.conflictDup 0 3 4 7)
theorem t195422_ok : checkTreeNode 11 72 13 [1,12,6,4,11,3,5,0,7,2] [] [] t195422 = true := by
  decide +kernel
def t195421 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195421_ok : checkTreeNode 11 72 13 [1,0,6,4,11,3,5,0,7,2] [12] [] t195421 = true := by
  decide +kernel
def t195420 : CertTree := (.branch false t213974 [(4,t213975),(7,t213976)])
theorem t195420_ok : checkTreeNode 11 72 13 [1,11,6,4,0,3,5,0,7,2] [] [] t195420 = true := by
  dsimp only [t195420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213974_ok,t213975_ok,t213976_ok]
  decide +kernel
def t195419 : CertTree := (.conflictDup 3 6 7 9)
theorem t195419_ok : checkTreeNode 11 72 13 [1,6,0,4,12,3,5,10,9,2] [] [] t195419 = true := by
  decide +kernel
def t195418 : CertTree := (.conflictDup 0 3 7 9)
theorem t195418_ok : checkTreeNode 11 72 13 [1,6,12,4,0,3,5,10,9,2] [] [] t195418 = true := by
  decide +kernel
def t195417 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195417_ok : checkTreeNode 11 72 13 [1,6,0,4,0,3,5,10,9,2] [12] [] t195417 = true := by
  decide +kernel
def t195416 : CertTree := (.conflictDup 3 6 6 8)
theorem t195416_ok : checkTreeNode 11 72 13 [1,6,0,4,10,3,5,12,9,2] [] [] t195416 = true := by
  decide +kernel
def t195415 : CertTree := (.conflictDup 1 3 4 7)
theorem t195415_ok : checkTreeNode 11 72 13 [1,6,12,4,10,3,5,0,9,2] [] [] t195415 = true := by
  decide +kernel
def t195414 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t195414_ok : checkTreeNode 11 72 13 [1,6,0,4,10,3,5,0,9,2] [12] [] t195414 = true := by
  decide +kernel
def t195413 : CertTree := (.conflictDup 0 4 7 9)
theorem t195413_ok : checkTreeNode 11 72 13 [1,6,10,4,0,3,5,12,9,2] [] [] t195413 = true := by
  decide +kernel
def t195412 : CertTree := (.conflictDup 1 4 4 7)
theorem t195412_ok : checkTreeNode 11 72 13 [1,6,10,4,12,3,5,0,9,2] [] [] t195412 = true := by
  decide +kernel
def t195411 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t195411_ok : checkTreeNode 11 72 13 [1,6,10,4,0,3,5,0,9,2] [12] [] t195411 = true := by
  decide +kernel
def t195410 : CertTree := (.advance 8 10 t213973)
theorem t195410_ok : checkTreeNode 11 72 13 [1,6,0,4,5,3,0,10,11,2] [] [] t195410 = true := by
  dsimp only [t195410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213973_ok]
  decide +kernel
def t195409 : CertTree := (.branch false t213970 [(2,t213971),(8,t213972)])
theorem t195409_ok : checkTreeNode 11 72 13 [1,6,0,4,5,3,11,10,0,2] [] [] t195409 = true := by
  dsimp only [t195409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213970_ok,t213971_ok,t213972_ok]
  decide +kernel
def t195408 : CertTree := (.conflictDup 3 6 7 10)
theorem t195408_ok : checkTreeNode 11 72 13 [1,0,5,4,12,3,7,11,6,2] [] [] t195408 = true := by
  decide +kernel
def t195407 : CertTree := (.conflictDup 1 3 7 9)
theorem t195407_ok : checkTreeNode 11 72 13 [1,12,5,4,0,3,7,11,6,2] [] [] t195407 = true := by
  decide +kernel
def t195406 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195406_ok : checkTreeNode 11 72 13 [1,0,5,4,0,3,7,11,6,2] [12] [] t195406 = true := by
  decide +kernel
def t195405 : CertTree := (.conflictDup 2 5 7 10)
theorem t195405_ok : checkTreeNode 11 72 13 [1,0,5,4,11,3,7,12,6,2] [] [] t195405 = true := by
  decide +kernel
def t195404 : CertTree := (.conflictDup 1 4 4 7)
theorem t195404_ok : checkTreeNode 11 72 13 [1,12,5,4,11,3,7,0,6,2] [] [] t195404 = true := by
  decide +kernel
def t195403 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195403_ok : checkTreeNode 11 72 13 [1,0,5,4,11,3,7,0,6,2] [12] [] t195403 = true := by
  decide +kernel
def t195402 : CertTree := (.branch false t213967 [(4,t213968),(7,t213969)])
theorem t195402_ok : checkTreeNode 11 72 13 [1,11,5,4,0,3,7,0,6,2] [] [] t195402 = true := by
  dsimp only [t195402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213967_ok,t213968_ok,t213969_ok]
  decide +kernel
def t195401 : CertTree := (.branch false t213964 [(1,t213965),(6,t213966)])
theorem t195401_ok : checkTreeNode 11 72 13 [1,0,5,4,7,3,0,12,6,2] [] [] t195401 = true := by
  dsimp only [t195401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213964_ok,t213965_ok,t213966_ok]
  decide +kernel
def t195400 : CertTree := (.dual 16 [(1,p 0xa94838a418420a21041a3082),(1,p 0x2a420e2106122082)] [])
theorem t195400_ok : checkTreeNode 11 72 13 [1,0,5,4,7,3,12,0,6,2] [] [] t195400 = true := by
  decide +kernel
def t195399 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t195399_ok : checkTreeNode 11 72 13 [1,12,5,4,7,3,0,0,6,2] [] [] t195399 = true := by
  decide +kernel
def t195398 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t195398_ok : checkTreeNode 11 72 13 [1,0,5,4,7,3,0,0,6,2] [12] [] t195398 = true := by
  decide +kernel
def t166658 : CertTree := (.conflictDup 3 6 8 10)
theorem t166658_ok : checkTreeNode 11 72 12 [1,7,0,4,6,3,0,5,11,2] [] [] t166658 = true := by
  decide +kernel
def t166657 : CertTree := (.branch false t195430 [(2,t195431),(8,t195432)])
theorem t166657_ok : checkTreeNode 11 72 12 [1,7,0,4,6,3,11,5,0,2] [] [] t166657 = true := by
  dsimp only [t166657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195430_ok,t195431_ok,t195432_ok]
  decide +kernel
def t166656 : CertTree := (.branch false t195427 [(6,t195428),(8,t195429)])
theorem t166656_ok : checkTreeNode 11 72 12 [1,7,11,4,6,3,0,5,0,2] [] [] t166656 = true := by
  dsimp only [t166656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195427_ok,t195428_ok,t195429_ok]
  decide +kernel
def t166655 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t166655_ok : checkTreeNode 11 72 12 [1,7,0,4,6,3,0,5,0,2] [11] [] t166655 = true := by
  decide +kernel
def t166654 : CertTree := (.conflictDup 3 5 7 10)
theorem t166654_ok : checkTreeNode 11 72 12 [1,6,0,4,11,3,9,5,8,2] [] [] t166654 = true := by
  decide +kernel
def t166653 : CertTree := (.conflictDup 2 4 7 10)
theorem t166653_ok : checkTreeNode 11 72 12 [1,6,11,4,0,3,9,5,8,2] [] [] t166653 = true := by
  decide +kernel
def t166652 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166652_ok : checkTreeNode 11 72 12 [1,6,0,4,0,3,9,5,8,2] [11] [] t166652 = true := by
  decide +kernel
def t166651 : CertTree := (.branch false t195424 [(1,t195425),(4,t195426)])
theorem t166651_ok : checkTreeNode 11 72 12 [1,0,6,4,0,3,5,11,7,2] [] [] t166651 = true := by
  dsimp only [t166651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195424_ok,t195425_ok,t195426_ok]
  decide +kernel
def t166650 : CertTree := (.branch false t195421 [(1,t195422),(7,t195423)])
theorem t166650_ok : checkTreeNode 11 72 12 [1,0,6,4,11,3,5,0,7,2] [] [] t166650 = true := by
  dsimp only [t166650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195421_ok,t195422_ok,t195423_ok]
  decide +kernel
def t166649 : CertTree := (.advance 0 2 t195420)
theorem t166649_ok : checkTreeNode 11 72 12 [1,11,6,4,0,3,5,0,7,2] [] [] t166649 = true := by
  dsimp only [t166649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195420_ok]
  decide +kernel
def t166648 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t166648_ok : checkTreeNode 11 72 12 [1,0,6,4,0,3,5,0,7,2] [11] [] t166648 = true := by
  decide +kernel
def t166647 : CertTree := (.branch false t195417 [(2,t195418),(4,t195419)])
theorem t166647_ok : checkTreeNode 11 72 12 [1,6,0,4,0,3,5,10,9,2] [] [] t166647 = true := by
  dsimp only [t166647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195417_ok,t195418_ok,t195419_ok]
  decide +kernel
def t166646 : CertTree := (.branch false t195414 [(2,t195415),(7,t195416)])
theorem t166646_ok : checkTreeNode 11 72 12 [1,6,0,4,10,3,5,0,9,2] [] [] t166646 = true := by
  dsimp only [t166646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195414_ok,t195415_ok,t195416_ok]
  decide +kernel
def t166645 : CertTree := (.branch false t195411 [(4,t195412),(7,t195413)])
theorem t166645_ok : checkTreeNode 11 72 12 [1,6,10,4,0,3,5,0,9,2] [] [] t166645 = true := by
  dsimp only [t166645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195411_ok,t195412_ok,t195413_ok]
  decide +kernel
def t166644 : CertTree := (.conflictDup 4 7 7 9)
theorem t166644_ok : checkTreeNode 11 72 12 [1,6,0,4,11,3,5,9,10,2] [] [] t166644 = true := by
  decide +kernel
def t166643 : CertTree := (.conflictDup 1 4 7 10)
theorem t166643_ok : checkTreeNode 11 72 12 [1,6,11,4,0,3,5,9,10,2] [] [] t166643 = true := by
  decide +kernel
def t166642 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166642_ok : checkTreeNode 11 72 12 [1,6,0,4,0,3,5,9,10,2] [11] [] t166642 = true := by
  decide +kernel
def t166641 : CertTree := (.conflictDup 3 5 8 10)
theorem t166641_ok : checkTreeNode 11 72 12 [1,6,0,4,9,3,5,10,11,2] [] [] t166641 = true := by
  decide +kernel
def t166640 : CertTree := (.conflictDup 2 4 6 8)
theorem t166640_ok : checkTreeNode 11 72 12 [1,6,11,4,9,3,5,10,0,2] [] [] t166640 = true := by
  decide +kernel
def t166639 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166639_ok : checkTreeNode 11 72 12 [1,6,0,4,9,3,5,10,0,2] [11] [] t166639 = true := by
  decide +kernel
def t166638 : CertTree := (.conflictDup 0 3 6 8)
theorem t166638_ok : checkTreeNode 11 72 12 [1,6,9,4,0,3,5,11,10,2] [] [] t166638 = true := by
  decide +kernel
def t166637 : CertTree := (.conflictDup 1 4 4 7)
theorem t166637_ok : checkTreeNode 11 72 12 [1,6,9,4,11,3,5,0,10,2] [] [] t166637 = true := by
  decide +kernel
def t166636 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72902946)] [])
theorem t166636_ok : checkTreeNode 11 72 12 [1,6,9,4,0,3,5,0,10,2] [11] [] t166636 = true := by
  decide +kernel
def t166635 : CertTree := (.advance 3 6 t195410)
theorem t166635_ok : checkTreeNode 11 72 12 [1,6,0,4,5,3,0,10,11,2] [] [] t166635 = true := by
  dsimp only [t166635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195410_ok]
  decide +kernel
def t166634 : CertTree := (.advance 3 6 t195409)
theorem t166634_ok : checkTreeNode 11 72 12 [1,6,0,4,5,3,11,10,0,2] [] [] t166634 = true := by
  dsimp only [t166634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195409_ok]
  decide +kernel
def t166633 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t166633_ok : checkTreeNode 11 72 12 [1,6,11,4,5,3,0,10,0,2] [] [] t166633 = true := by
  decide +kernel
def t166632 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t166632_ok : checkTreeNode 11 72 12 [1,6,0,4,5,3,0,10,0,2] [11] [] t166632 = true := by
  decide +kernel
def t166631 : CertTree := (.branch false t195406 [(1,t195407),(4,t195408)])
theorem t166631_ok : checkTreeNode 11 72 12 [1,0,5,4,0,3,7,11,6,2] [] [] t166631 = true := by
  dsimp only [t166631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195406_ok,t195407_ok,t195408_ok]
  decide +kernel
def t166630 : CertTree := (.branch false t195403 [(1,t195404),(7,t195405)])
theorem t166630_ok : checkTreeNode 11 72 12 [1,0,5,4,11,3,7,0,6,2] [] [] t166630 = true := by
  dsimp only [t166630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195403_ok,t195404_ok,t195405_ok]
  decide +kernel
def t166629 : CertTree := (.advance 0 2 t195402)
theorem t166629_ok : checkTreeNode 11 72 12 [1,11,5,4,0,3,7,0,6,2] [] [] t166629 = true := by
  dsimp only [t166629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195402_ok]
  decide +kernel
def t166628 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t166628_ok : checkTreeNode 11 72 12 [1,0,5,4,0,3,7,0,6,2] [11] [] t166628 = true := by
  decide +kernel
def t166627 : CertTree := (.branch false t195398 [(1,t195399),(6,t195400),(7,t195401)])
theorem t166627_ok : checkTreeNode 11 72 12 [1,0,5,4,7,3,0,0,6,2] [] [] t166627 = true := by
  dsimp only [t166627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195398_ok,t195399_ok,t195400_ok,t195401_ok]
  decide +kernel
def t130089 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t130089_ok : checkTreeNode 11 72 11 [1,7,0,4,0,3,6,5,10,2] [] [] t130089 = true := by
  decide +kernel
def t130088 : CertTree := (.conflictDup 3 5 5 8)
theorem t130088_ok : checkTreeNode 11 72 11 [1,7,0,4,10,3,6,5,0,2] [] [] t130088 = true := by
  decide +kernel
def t130087 : CertTree := (.conflictDup 2 4 5 8)
theorem t130087_ok : checkTreeNode 11 72 11 [1,7,10,4,0,3,6,5,0,2] [] [] t130087 = true := by
  decide +kernel
def t130086 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t130086_ok : checkTreeNode 11 72 11 [1,7,0,4,0,3,6,5,0,2] [10] [] t130086 = true := by
  decide +kernel
def t130085 : CertTree := (.branch false t166655 [(2,t166656),(6,t166657),(8,t166658)])
theorem t130085_ok : checkTreeNode 11 72 11 [1,7,0,4,6,3,0,5,0,2] [] [] t130085 = true := by
  dsimp only [t130085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166655_ok,t166656_ok,t166657_ok,t166658_ok]
  decide +kernel
def t130084 : CertTree := (.branch false t166652 [(2,t166653),(4,t166654)])
theorem t130084_ok : checkTreeNode 11 72 11 [1,6,0,4,0,3,9,5,8,2] [] [] t130084 = true := by
  dsimp only [t130084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166652_ok,t166653_ok,t166654_ok]
  decide +kernel
def t130083 : CertTree := (.branch false t166648 [(1,t166649),(4,t166650),(7,t166651)])
theorem t130083_ok : checkTreeNode 11 72 11 [1,0,6,4,0,3,5,0,7,2] [] [] t130083 = true := by
  dsimp only [t130083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166648_ok,t166649_ok,t166650_ok,t166651_ok]
  decide +kernel
def t130082 : CertTree := (.advance 8 10 t166647)
theorem t130082_ok : checkTreeNode 11 72 11 [1,6,0,4,0,3,5,10,9,2] [] [] t130082 = true := by
  dsimp only [t130082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166647_ok]
  decide +kernel
def t130081 : CertTree := (.advance 8 10 t166646)
theorem t130081_ok : checkTreeNode 11 72 11 [1,6,0,4,10,3,5,0,9,2] [] [] t130081 = true := by
  dsimp only [t130081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166646_ok]
  decide +kernel
def t130080 : CertTree := (.advance 8 10 t166645)
theorem t130080_ok : checkTreeNode 11 72 11 [1,6,10,4,0,3,5,0,9,2] [] [] t130080 = true := by
  dsimp only [t130080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166645_ok]
  decide +kernel
def t130079 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t130079_ok : checkTreeNode 11 72 11 [1,6,0,4,0,3,5,0,9,2] [10] [] t130079 = true := by
  decide +kernel
def t130078 : CertTree := (.branch false t166642 [(2,t166643),(4,t166644)])
theorem t130078_ok : checkTreeNode 11 72 11 [1,6,0,4,0,3,5,9,10,2] [] [] t130078 = true := by
  dsimp only [t130078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166642_ok,t166643_ok,t166644_ok]
  decide +kernel
def t130077 : CertTree := (.conflictDup 3 5 6 8)
theorem t130077_ok : checkTreeNode 11 72 11 [1,6,0,4,10,3,5,9,0,2] [] [] t130077 = true := by
  decide +kernel
def t130076 : CertTree := (.conflictDup 2 4 6 8)
theorem t130076_ok : checkTreeNode 11 72 11 [1,6,10,4,0,3,5,9,0,2] [] [] t130076 = true := by
  decide +kernel
def t130075 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130075_ok : checkTreeNode 11 72 11 [1,6,0,4,0,3,5,9,0,2] [10] [] t130075 = true := by
  decide +kernel
def t130074 : CertTree := (.conflictDup 4 6 8 10)
theorem t130074_ok : checkTreeNode 11 72 11 [1,6,0,4,9,3,5,0,10,2] [] [] t130074 = true := by
  decide +kernel
def t130073 : CertTree := (.branch false t166639 [(2,t166640),(8,t166641)])
theorem t130073_ok : checkTreeNode 11 72 11 [1,6,0,4,9,3,5,10,0,2] [] [] t130073 = true := by
  dsimp only [t130073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166639_ok,t166640_ok,t166641_ok]
  decide +kernel
def t130072 : CertTree := (.conflictDup 0 3 4 7)
theorem t130072_ok : checkTreeNode 11 72 11 [1,6,10,4,9,3,5,0,0,2] [] [] t130072 = true := by
  decide +kernel
def t130071 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t130071_ok : checkTreeNode 11 72 11 [1,6,0,4,9,3,5,0,0,2] [10] [] t130071 = true := by
  decide +kernel
def t130070 : CertTree := (.branch false t166636 [(4,t166637),(7,t166638)])
theorem t130070_ok : checkTreeNode 11 72 11 [1,6,9,4,0,3,5,0,10,2] [] [] t130070 = true := by
  dsimp only [t130070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166636_ok,t166637_ok,t166638_ok]
  decide +kernel
def t130069 : CertTree := (.conflictDup 1 3 6 8)
theorem t130069_ok : checkTreeNode 11 72 11 [1,6,9,4,0,3,5,10,0,2] [] [] t130069 = true := by
  decide +kernel
def t130068 : CertTree := (.conflictDup 2 4 4 6)
theorem t130068_ok : checkTreeNode 11 72 11 [1,6,9,4,10,3,5,0,0,2] [] [] t130068 = true := by
  decide +kernel
def t130067 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130067_ok : checkTreeNode 11 72 11 [1,6,9,4,0,3,5,0,0,2] [10] [] t130067 = true := by
  decide +kernel
def t130066 : CertTree := (.conflictDup 3 6 8 10)
theorem t130066_ok : checkTreeNode 11 72 11 [1,6,0,4,5,3,0,0,10,2] [] [] t130066 = true := by
  decide +kernel
def t130065 : CertTree := (.branch false t166632 [(2,t166633),(6,t166634),(8,t166635)])
theorem t130065_ok : checkTreeNode 11 72 11 [1,6,0,4,5,3,0,10,0,2] [] [] t130065 = true := by
  dsimp only [t130065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166632_ok,t166633_ok,t166634_ok,t166635_ok]
  decide +kernel
def t130064 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130064_ok : checkTreeNode 11 72 11 [1,6,0,4,5,3,10,0,0,2] [] [] t130064 = true := by
  decide +kernel
def t130063 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t130063_ok : checkTreeNode 11 72 11 [1,6,10,4,5,3,0,0,0,2] [] [] t130063 = true := by
  decide +kernel
def t130062 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t130062_ok : checkTreeNode 11 72 11 [1,6,0,4,5,3,0,0,0,2] [10] [] t130062 = true := by
  decide +kernel
def t130061 : CertTree := (.conflictDup 5 7 7 9)
theorem t130061_ok : checkTreeNode 11 72 11 [1,0,5,4,0,3,10,7,6,2] [] [] t130061 = true := by
  decide +kernel
def t130060 : CertTree := (.conflictDup 4 6 7 9)
theorem t130060_ok : checkTreeNode 11 72 11 [1,0,5,4,10,3,0,7,6,2] [] [] t130060 = true := by
  decide +kernel
def t130059 : CertTree := (.conflictDup 1 3 7 10)
theorem t130059_ok : checkTreeNode 11 72 11 [1,10,5,4,0,3,0,7,6,2] [] [] t130059 = true := by
  decide +kernel
def t130058 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t130058_ok : checkTreeNode 11 72 11 [1,0,5,4,0,3,0,7,6,2] [10] [] t130058 = true := by
  decide +kernel
def t130057 : CertTree := (.branch false t166628 [(1,t166629),(4,t166630),(7,t166631)])
theorem t130057_ok : checkTreeNode 11 72 11 [1,0,5,4,0,3,7,0,6,2] [] [] t130057 = true := by
  dsimp only [t130057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166628_ok,t166629_ok,t166630_ok,t166631_ok]
  decide +kernel
def t130056 : CertTree := (.advance 3 5 t166627)
theorem t130056_ok : checkTreeNode 11 72 11 [1,0,5,4,7,3,0,0,6,2] [] [] t130056 = true := by
  dsimp only [t130056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166627_ok]
  decide +kernel
def t90492 : CertTree := (.branch false t130086 [(2,t130087),(4,t130088),(8,t130089)])
theorem t90492_ok : checkTreeNode 11 72 10 [1,7,0,4,0,3,6,5,0,2] [] [] t90492 = true := by
  dsimp only [t90492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130086_ok,t130087_ok,t130088_ok,t130089_ok]
  decide +kernel
def t90491 : CertTree := (.advance 3 5 t130085)
theorem t90491_ok : checkTreeNode 11 72 10 [1,7,0,4,6,3,0,5,0,2] [] [] t90491 = true := by
  dsimp only [t90491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130085_ok]
  decide +kernel
def t90490 : CertTree := (.advance 8 10 t130084)
theorem t90490_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,9,5,8,2] [] [] t90490 = true := by
  dsimp only [t90490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130084_ok]
  decide +kernel
def t90489 : CertTree := (.conflictDup 3 5 7 9)
theorem t90489_ok : checkTreeNode 11 72 10 [1,6,0,4,9,3,0,5,8,2] [] [] t90489 = true := by
  decide +kernel
def t90488 : CertTree := (.conflictDup 1 3 7 10)
theorem t90488_ok : checkTreeNode 11 72 10 [1,6,9,4,0,3,0,5,8,2] [] [] t90488 = true := by
  decide +kernel
def t90487 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t90487_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,0,5,8,2] [9] [] t90487 = true := by
  decide +kernel
def t90486 : CertTree := (.conflictDup 5 7 8 10)
theorem t90486_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,8,5,9,2] [] [] t90486 = true := by
  decide +kernel
def t90485 : CertTree := (.conflictDup 3 5 6 8)
theorem t90485_ok : checkTreeNode 11 72 10 [1,6,0,4,9,3,8,5,0,2] [] [] t90485 = true := by
  decide +kernel
def t90484 : CertTree := (.conflictDup 2 4 6 8)
theorem t90484_ok : checkTreeNode 11 72 10 [1,6,9,4,0,3,8,5,0,2] [] [] t90484 = true := by
  decide +kernel
def t90483 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90483_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,8,5,0,2] [9] [] t90483 = true := by
  decide +kernel
def t90482 : CertTree := (.conflictDup 4 6 8 10)
theorem t90482_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,0,5,9,2] [] [] t90482 = true := by
  decide +kernel
def t90481 : CertTree := (.conflictDup 3 5 5 7)
theorem t90481_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,9,5,0,2] [] [] t90481 = true := by
  decide +kernel
def t90480 : CertTree := (.conflictDup 1 3 3 6)
theorem t90480_ok : checkTreeNode 11 72 10 [1,6,9,4,8,3,0,5,0,2] [] [] t90480 = true := by
  decide +kernel
def t90479 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t90479_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,0,5,0,2] [9] [] t90479 = true := by
  decide +kernel
def t90478 : CertTree := (.conflictDup 1 3 7 9)
theorem t90478_ok : checkTreeNode 11 72 10 [1,6,8,4,0,3,0,5,9,2] [] [] t90478 = true := by
  decide +kernel
def t90477 : CertTree := (.conflictDup 1 3 6 8)
theorem t90477_ok : checkTreeNode 11 72 10 [1,6,8,4,0,3,9,5,0,2] [] [] t90477 = true := by
  decide +kernel
def t90476 : CertTree := (.conflictDup 2 4 4 6)
theorem t90476_ok : checkTreeNode 11 72 10 [1,6,8,4,9,3,0,5,0,2] [] [] t90476 = true := by
  decide +kernel
def t90475 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90475_ok : checkTreeNode 11 72 10 [1,6,8,4,0,3,0,5,0,2] [9] [] t90475 = true := by
  decide +kernel
def t90474 : CertTree := (.advance 2 4 t130083)
theorem t90474_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,5,0,7,2] [] [] t90474 = true := by
  dsimp only [t90474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130083_ok]
  decide +kernel
def t90473 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t90473_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,5,7,9,2] [] [] t90473 = true := by
  decide +kernel
def t90472 : CertTree := (.conflictDup 4 6 6 8)
theorem t90472_ok : checkTreeNode 11 72 10 [1,0,6,4,9,3,5,7,0,2] [] [] t90472 = true := by
  decide +kernel
def t90471 : CertTree := (.conflictDup 1 3 5 8)
theorem t90471_ok : checkTreeNode 11 72 10 [1,9,6,4,0,3,5,7,0,2] [] [] t90471 = true := by
  decide +kernel
def t90470 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t90470_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,5,7,0,2] [9] [] t90470 = true := by
  decide +kernel
def t90469 : CertTree := (.branch false t130079 [(2,t130080),(4,t130081),(7,t130082)])
theorem t90469_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,5,0,9,2] [] [] t90469 = true := by
  dsimp only [t90469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130079_ok,t130080_ok,t130081_ok,t130082_ok]
  decide +kernel
def t90468 : CertTree := (.branch false t130075 [(2,t130076),(4,t130077),(8,t130078)])
theorem t90468_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,5,9,0,2] [] [] t90468 = true := by
  dsimp only [t90468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130075_ok,t130076_ok,t130077_ok,t130078_ok]
  decide +kernel
def t90467 : CertTree := (.branch false t130071 [(2,t130072),(7,t130073),(8,t130074)])
theorem t90467_ok : checkTreeNode 11 72 10 [1,6,0,4,9,3,5,0,0,2] [] [] t90467 = true := by
  dsimp only [t90467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130071_ok,t130072_ok,t130073_ok,t130074_ok]
  decide +kernel
def t90466 : CertTree := (.branch false t130067 [(4,t130068),(7,t130069),(8,t130070)])
theorem t90466_ok : checkTreeNode 11 72 10 [1,6,9,4,0,3,5,0,0,2] [] [] t90466 = true := by
  dsimp only [t90466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130067_ok,t130068_ok,t130069_ok,t130070_ok]
  decide +kernel
def t90465 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t90465_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,5,0,0,2] [9] [] t90465 = true := by
  decide +kernel
def t90464 : CertTree := (.branch false t130062 [(2,t130063),(6,t130064),(7,t130065),(8,t130066)])
theorem t90464_ok : checkTreeNode 11 72 10 [1,6,0,4,5,3,0,0,0,2] [] [] t90464 = true := by
  dsimp only [t90464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130062_ok,t130063_ok,t130064_ok,t130065_ok,t130066_ok]
  decide +kernel
def t90463 : CertTree := (.branch false t130058 [(1,t130059),(4,t130060),(6,t130061)])
theorem t90463_ok : checkTreeNode 11 72 10 [1,0,5,4,0,3,0,7,6,2] [] [] t90463 = true := by
  dsimp only [t90463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130058_ok,t130059_ok,t130060_ok,t130061_ok]
  decide +kernel
def t90462 : CertTree := (.advance 5 7 t130057)
theorem t90462_ok : checkTreeNode 11 72 10 [1,0,5,4,0,3,7,0,6,2] [] [] t90462 = true := by
  dsimp only [t90462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130057_ok]
  decide +kernel
def t90461 : CertTree := (.advance 4 6 t130056)
theorem t90461_ok : checkTreeNode 11 72 10 [1,0,5,4,7,3,0,0,6,2] [] [] t90461 = true := by
  dsimp only [t90461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130056_ok]
  decide +kernel
def t54564 : CertTree := (.advance 5 7 t90492)
theorem t54564_ok : checkTreeNode 11 72 9 [1,7,0,4,0,3,6,5,0,2] [] [] t54564 = true := by
  dsimp only [t54564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90492_ok]
  decide +kernel
def t54563 : CertTree := (.conflictDup 3 5 8 10)
theorem t54563_ok : checkTreeNode 11 72 9 [1,0,7,4,6,3,0,5,8,2] [] [] t54563 = true := by
  decide +kernel
def t54562 : CertTree := (.conflictDup 3 6 6 8)
theorem t54562_ok : checkTreeNode 11 72 9 [1,0,7,4,6,3,8,5,0,2] [] [] t54562 = true := by
  decide +kernel
def t54561 : CertTree := (.conflictDup 0 2 4 6)
theorem t54561_ok : checkTreeNode 11 72 9 [1,8,7,4,6,3,0,5,0,2] [] [] t54561 = true := by
  decide +kernel
def t54560 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54560_ok : checkTreeNode 11 72 9 [1,0,7,4,6,3,0,5,0,2] [8] [] t54560 = true := by
  decide +kernel
def t54559 : CertTree := (.advance 4 6 t90491)
theorem t54559_ok : checkTreeNode 11 72 9 [1,7,0,4,6,3,0,5,0,2] [] [] t54559 = true := by
  dsimp only [t54559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90491_ok]
  decide +kernel
def t54558 : CertTree := (.dual 10000 [(909,p 0x1e314814a3122082),(909,p 0xf18a40e1882),(455,p 0xa1082)] [])
theorem t54558_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,8,5,7,2] [] [] t54558 = true := by
  decide +kernel
def t54557 : CertTree := (.conflictDup 3 5 7 9)
theorem t54557_ok : checkTreeNode 11 72 9 [1,0,6,4,8,3,0,5,7,2] [] [] t54557 = true := by
  decide +kernel
def t54556 : CertTree := (.conflictDup 0 2 8 10)
theorem t54556_ok : checkTreeNode 11 72 9 [1,8,6,4,0,3,0,5,7,2] [] [] t54556 = true := by
  decide +kernel
def t54555 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54555_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,0,5,7,2] [8] [] t54555 = true := by
  decide +kernel
def t54554 : CertTree := (.branch false t90487 [(2,t90488),(4,t90489),(6,t90490)])
theorem t54554_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,0,5,8,2] [] [] t54554 = true := by
  dsimp only [t54554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90487_ok,t90488_ok,t90489_ok,t90490_ok]
  decide +kernel
def t54553 : CertTree := (.branch false t90483 [(2,t90484),(4,t90485),(8,t90486)])
theorem t54553_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,8,5,0,2] [] [] t54553 = true := by
  dsimp only [t54553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90483_ok,t90484_ok,t90485_ok,t90486_ok]
  decide +kernel
def t54552 : CertTree := (.branch false t90479 [(2,t90480),(6,t90481),(8,t90482)])
theorem t54552_ok : checkTreeNode 11 72 9 [1,6,0,4,8,3,0,5,0,2] [] [] t54552 = true := by
  dsimp only [t54552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90479_ok,t90480_ok,t90481_ok,t90482_ok]
  decide +kernel
def t54551 : CertTree := (.branch false t90475 [(4,t90476),(6,t90477),(8,t90478)])
theorem t54551_ok : checkTreeNode 11 72 9 [1,6,8,4,0,3,0,5,0,2] [] [] t54551 = true := by
  dsimp only [t54551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90475_ok,t90476_ok,t90477_ok,t90478_ok]
  decide +kernel
def t54550 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54550_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,0,5,0,2] [8] [] t54550 = true := by
  decide +kernel
def t54549 : CertTree := (.advance 8 10 t90474)
theorem t54549_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,5,0,7,2] [] [] t54549 = true := by
  dsimp only [t54549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90474_ok]
  decide +kernel
def t54548 : CertTree := (.branch false t90470 [(1,t90471),(4,t90472),(8,t90473)])
theorem t54548_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,5,7,0,2] [] [] t54548 = true := by
  dsimp only [t54548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90470_ok,t90471_ok,t90472_ok,t90473_ok]
  decide +kernel
def t54547 : CertTree := (.branch false t90465 [(2,t90466),(4,t90467),(7,t90468),(8,t90469)])
theorem t54547_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,5,0,0,2] [] [] t54547 = true := by
  dsimp only [t54547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90465_ok,t90466_ok,t90467_ok,t90468_ok,t90469_ok]
  decide +kernel
def t54546 : CertTree := (.advance 3 5 t90464)
theorem t54546_ok : checkTreeNode 11 72 9 [1,6,0,4,5,3,0,0,0,2] [] [] t54546 = true := by
  dsimp only [t54546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90464_ok]
  decide +kernel
def t54545 : CertTree := (.advance 2 4 t90463)
theorem t54545_ok : checkTreeNode 11 72 9 [1,0,5,4,0,3,0,7,6,2] [] [] t54545 = true := by
  dsimp only [t54545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90463_ok]
  decide +kernel
def t54544 : CertTree := (.advance 2 4 t90462)
theorem t54544_ok : checkTreeNode 11 72 9 [1,0,5,4,0,3,7,0,6,2] [] [] t54544 = true := by
  dsimp only [t54544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90462_ok]
  decide +kernel
def t54543 : CertTree := (.advance 2 4 t90461)
theorem t54543_ok : checkTreeNode 11 72 9 [1,0,5,4,7,3,0,0,6,2] [] [] t54543 = true := by
  dsimp only [t54543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90461_ok]
  decide +kernel
def t54542 : CertTree := (.conflictDup 5 7 8 10)
theorem t54542_ok : checkTreeNode 11 72 9 [1,0,5,4,0,3,7,6,8,2] [] [] t54542 = true := by
  decide +kernel
def t54541 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54541_ok : checkTreeNode 11 72 9 [1,0,5,4,8,3,7,6,0,2] [] [] t54541 = true := by
  decide +kernel
def t54540 : CertTree := (.conflictDup 1 3 6 8)
theorem t54540_ok : checkTreeNode 11 72 9 [1,8,5,4,0,3,7,6,0,2] [] [] t54540 = true := by
  decide +kernel
def t54539 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54539_ok : checkTreeNode 11 72 9 [1,0,5,4,0,3,7,6,0,2] [8] [] t54539 = true := by
  decide +kernel
def t28094 : CertTree := (.dual 10000 [(833,p 0x34629048a1082),(2500,p 0x2c529048a1082),(1667,p 0x529448a1082)] [])
theorem t28094_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,7,5,6,2] [] [] t28094 = true := by
  decide +kernel
def t28093 : CertTree := (.conflictDup 3 5 7 9)
theorem t28093_ok : checkTreeNode 11 72 8 [1,0,0,4,7,3,0,5,6,2] [] [] t28093 = true := by
  decide +kernel
def t28092 : CertTree := (.conflictDup 2 4 7 9)
theorem t28092_ok : checkTreeNode 11 72 8 [1,0,7,4,0,3,0,5,6,2] [] [] t28092 = true := by
  decide +kernel
def t28091 : CertTree := (.conflictDup 0 2 8 10)
theorem t28091_ok : checkTreeNode 11 72 8 [1,7,0,4,0,3,0,5,6,2] [] [] t28091 = true := by
  decide +kernel
def t28090 : CertTree := (.dual 10000 [(833,p 0x2a51cc3c72906922082),(834,p 0x1e39cc34629048e1882)] [])
theorem t28090_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,5,6,2] [7] [] t28090 = true := by
  decide +kernel
def t28089 : CertTree := (.conflictDup 5 7 8 10)
theorem t28089_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,6,5,7,2] [] [] t28089 = true := by
  decide +kernel
def t28088 : CertTree := (.conflictDup 3 5 6 8)
theorem t28088_ok : checkTreeNode 11 72 8 [1,0,0,4,7,3,6,5,0,2] [] [] t28088 = true := by
  decide +kernel
def t28087 : CertTree := (.conflictDup 2 4 6 8)
theorem t28087_ok : checkTreeNode 11 72 8 [1,0,7,4,0,3,6,5,0,2] [] [] t28087 = true := by
  decide +kernel
def t28086 : CertTree := (.advance 0 2 t54564)
theorem t28086_ok : checkTreeNode 11 72 8 [1,7,0,4,0,3,6,5,0,2] [] [] t28086 = true := by
  dsimp only [t28086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54564_ok]
  decide +kernel
def t28085 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28085_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,6,5,0,2] [7] [] t28085 = true := by
  decide +kernel
def t28084 : CertTree := (.conflictDup 4 6 8 10)
theorem t28084_ok : checkTreeNode 11 72 8 [1,0,0,4,6,3,0,5,7,2] [] [] t28084 = true := by
  decide +kernel
def t28083 : CertTree := (.conflictDup 3 5 5 7)
theorem t28083_ok : checkTreeNode 11 72 8 [1,0,0,4,6,3,7,5,0,2] [] [] t28083 = true := by
  decide +kernel
def t28082 : CertTree := (.branch false t54560 [(1,t54561),(6,t54562),(8,t54563)])
theorem t28082_ok : checkTreeNode 11 72 8 [1,0,7,4,6,3,0,5,0,2] [] [] t28082 = true := by
  dsimp only [t28082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54560_ok,t54561_ok,t54562_ok,t54563_ok]
  decide +kernel
def t28081 : CertTree := (.advance 0 2 t54559)
theorem t28081_ok : checkTreeNode 11 72 8 [1,7,0,4,6,3,0,5,0,2] [] [] t28081 = true := by
  dsimp only [t28081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54559_ok]
  decide +kernel
def t28080 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28080_ok : checkTreeNode 11 72 8 [1,0,0,4,6,3,0,5,0,2] [7] [] t28080 = true := by
  decide +kernel
def t28079 : CertTree := (.branch false t54555 [(1,t54556),(4,t54557),(6,t54558)])
theorem t28079_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,0,5,7,2] [] [] t28079 = true := by
  dsimp only [t28079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54555_ok,t54556_ok,t54557_ok,t54558_ok]
  decide +kernel
def t28078 : CertTree := (.conflictDup 2 4 5 7)
theorem t28078_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,7,5,0,2] [] [] t28078 = true := by
  decide +kernel
def t28077 : CertTree := (.conflictDup 2 4 4 6)
theorem t28077_ok : checkTreeNode 11 72 8 [1,0,6,4,7,3,0,5,0,2] [] [] t28077 = true := by
  decide +kernel
def t28076 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t28076_ok : checkTreeNode 11 72 8 [1,7,6,4,0,3,0,5,0,2] [] [] t28076 = true := by
  decide +kernel
def t28075 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28075_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,0,5,0,2] [7] [] t28075 = true := by
  decide +kernel
def t28074 : CertTree := (.branch false t54550 [(2,t54551),(4,t54552),(6,t54553),(8,t54554)])
theorem t28074_ok : checkTreeNode 11 72 8 [1,6,0,4,0,3,0,5,0,2] [] [] t28074 = true := by
  dsimp only [t28074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54550_ok,t54551_ok,t54552_ok,t54553_ok,t54554_ok]
  decide +kernel
def t28073 : CertTree := (.dual 10000 [(833,p 0x34629048a1082),(2500,p 0x2c529048a1082),(1667,p 0x529448a1082)] [])
theorem t28073_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,5,6,7,2] [] [] t28073 = true := by
  decide +kernel
def t28072 : CertTree := (.conflictDup 3 5 6 8)
theorem t28072_ok : checkTreeNode 11 72 8 [1,0,0,4,7,3,5,6,0,2] [] [] t28072 = true := by
  decide +kernel
def t28071 : CertTree := (.conflictDup 2 4 6 8)
theorem t28071_ok : checkTreeNode 11 72 8 [1,0,7,4,0,3,5,6,0,2] [] [] t28071 = true := by
  decide +kernel
def t28070 : CertTree := (.conflictDup 0 2 5 7)
theorem t28070_ok : checkTreeNode 11 72 8 [1,7,0,4,0,3,5,6,0,2] [] [] t28070 = true := by
  decide +kernel
def t28069 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28069_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,5,6,0,2] [7] [] t28069 = true := by
  decide +kernel
def t28068 : CertTree := (.advance 5 7 t54549)
theorem t28068_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,5,0,7,2] [] [] t28068 = true := by
  dsimp only [t28068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54549_ok]
  decide +kernel
def t28067 : CertTree := (.advance 5 7 t54548)
theorem t28067_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,5,7,0,2] [] [] t28067 = true := by
  dsimp only [t28067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54548_ok]
  decide +kernel
def t28066 : CertTree := (.conflictDup 2 4 4 6)
theorem t28066_ok : checkTreeNode 11 72 8 [1,0,6,4,7,3,5,0,0,2] [] [] t28066 = true := by
  decide +kernel
def t28065 : CertTree := (.conflictDup 0 2 5 7)
theorem t28065_ok : checkTreeNode 11 72 8 [1,7,6,4,0,3,5,0,0,2] [] [] t28065 = true := by
  decide +kernel
def t28064 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t28064_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,5,0,0,2] [7] [] t28064 = true := by
  decide +kernel
def t28063 : CertTree := (.advance 5 7 t54547)
theorem t28063_ok : checkTreeNode 11 72 8 [1,6,0,4,0,3,5,0,0,2] [] [] t28063 = true := by
  dsimp only [t28063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54547_ok]
  decide +kernel
def t28062 : CertTree := (.conflictDup 3 5 8 10)
theorem t28062_ok : checkTreeNode 11 72 8 [1,0,0,4,5,3,0,6,7,2] [] [] t28062 = true := by
  decide +kernel
def t28061 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28061_ok : checkTreeNode 11 72 8 [1,0,0,4,5,3,7,6,0,2] [] [] t28061 = true := by
  decide +kernel
def t28060 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t28060_ok : checkTreeNode 11 72 8 [1,0,7,4,5,3,0,6,0,2] [] [] t28060 = true := by
  decide +kernel
def t28059 : CertTree := (.conflictDup 0 2 4 6)
theorem t28059_ok : checkTreeNode 11 72 8 [1,7,0,4,5,3,0,6,0,2] [] [] t28059 = true := by
  decide +kernel
def t28058 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28058_ok : checkTreeNode 11 72 8 [1,0,0,4,5,3,0,6,0,2] [7] [] t28058 = true := by
  decide +kernel
def t28057 : CertTree := (.advance 4 6 t54546)
theorem t28057_ok : checkTreeNode 11 72 8 [1,6,0,4,5,3,0,0,0,2] [] [] t28057 = true := by
  dsimp only [t28057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54546_ok]
  decide +kernel
def t28056 : CertTree := (.advance 8 10 t54545)
theorem t28056_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,7,6,2] [] [] t28056 = true := by
  dsimp only [t28056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54545_ok]
  decide +kernel
def t28055 : CertTree := (.advance 8 10 t54544)
theorem t28055_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,7,0,6,2] [] [] t28055 = true := by
  dsimp only [t28055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54544_ok]
  decide +kernel
def t28054 : CertTree := (.advance 8 10 t54543)
theorem t28054_ok : checkTreeNode 11 72 8 [1,0,5,4,7,3,0,0,6,2] [] [] t28054 = true := by
  dsimp only [t28054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54543_ok]
  decide +kernel
def t28053 : CertTree := (.conflictDup 0 2 8 10)
theorem t28053_ok : checkTreeNode 11 72 8 [1,7,5,4,0,3,0,0,6,2] [] [] t28053 = true := by
  decide +kernel
def t28052 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t28052_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,0,6,2] [7] [] t28052 = true := by
  decide +kernel
def t28051 : CertTree := (.conflictDup 2 4 8 10)
theorem t28051_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,6,7,2] [] [] t28051 = true := by
  decide +kernel
def t28050 : CertTree := (.branch false t54539 [(1,t54540),(4,t54541),(8,t54542)])
theorem t28050_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,7,6,0,2] [] [] t28050 = true := by
  dsimp only [t28050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54539_ok,t54540_ok,t54541_ok,t54542_ok]
  decide +kernel
def t28049 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t28049_ok : checkTreeNode 11 72 8 [1,0,5,4,7,3,0,6,0,2] [] [] t28049 = true := by
  decide +kernel
def t28048 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t28048_ok : checkTreeNode 11 72 8 [1,7,5,4,0,3,0,6,0,2] [] [] t28048 = true := by
  decide +kernel
def t28047 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28047_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,6,0,2] [7] [] t28047 = true := by
  decide +kernel
def t11639 : CertTree := (.branch false t28090 [(1,t28091),(2,t28092),(4,t28093),(6,t28094)])
theorem t11639_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,5,6,2] [] [] t11639 = true := by
  dsimp only [t11639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28090_ok,t28091_ok,t28092_ok,t28093_ok,t28094_ok]
  decide +kernel
def t11638 : CertTree := (.branch false t28085 [(1,t28086),(2,t28087),(4,t28088),(8,t28089)])
theorem t11638_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,5,0,2] [] [] t11638 = true := by
  dsimp only [t11638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28085_ok,t28086_ok,t28087_ok,t28088_ok,t28089_ok]
  decide +kernel
def t11637 : CertTree := (.branch false t28080 [(1,t28081),(2,t28082),(6,t28083),(8,t28084)])
theorem t11637_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,5,0,2] [] [] t11637 = true := by
  dsimp only [t11637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28080_ok,t28081_ok,t28082_ok,t28083_ok,t28084_ok]
  decide +kernel
def t11636 : CertTree := (.branch false t28075 [(1,t28076),(4,t28077),(6,t28078),(8,t28079)])
theorem t11636_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,5,0,2] [] [] t11636 = true := by
  dsimp only [t11636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28075_ok,t28076_ok,t28077_ok,t28078_ok,t28079_ok]
  decide +kernel
def t11635 : CertTree := (.advance 0 2 t28074)
theorem t11635_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,5,0,2] [] [] t11635 = true := by
  dsimp only [t11635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28074_ok]
  decide +kernel
def t11634 : CertTree := (.dual 10001 [(185,p 0x1529282a51cc4472906962882),(741,p 0x1529282a41cc3c62905922082),(741,p 0x1529282239cc34629048e1882),(555,p 0xa4a439ce14a50a1082)] [])
theorem t11634_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,5,0,2] [6] [] t11634 = true := by
  decide +kernel
def t11633 : CertTree := (.conflictDup 5 7 8 10)
theorem t11633_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,0,6,2] [] [] t11633 = true := by
  decide +kernel
def t11632 : CertTree := (.branch false t28069 [(1,t28070),(2,t28071),(4,t28072),(8,t28073)])
theorem t11632_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,6,0,2] [] [] t11632 = true := by
  dsimp only [t11632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28069_ok,t28070_ok,t28071_ok,t28072_ok,t28073_ok]
  decide +kernel
def t11631 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11631_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,5,0,0,2] [] [] t11631 = true := by
  decide +kernel
def t11630 : CertTree := (.branch false t28064 [(1,t28065),(4,t28066),(7,t28067),(8,t28068)])
theorem t11630_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,5,0,0,2] [] [] t11630 = true := by
  dsimp only [t11630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28064_ok,t28065_ok,t28066_ok,t28067_ok,t28068_ok]
  decide +kernel
def t11629 : CertTree := (.advance 0 2 t28063)
theorem t11629_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,5,0,0,2] [] [] t11629 = true := by
  dsimp only [t11629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28063_ok]
  decide +kernel
def t11628 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11628_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,0,0,2] [6] [] t11628 = true := by
  decide +kernel
def t11627 : CertTree := (.conflictDup 4 6 8 10)
theorem t11627_ok : checkTreeNode 11 72 7 [1,0,0,4,5,3,0,0,6,2] [] [] t11627 = true := by
  decide +kernel
def t11626 : CertTree := (.branch false t28058 [(1,t28059),(2,t28060),(6,t28061),(8,t28062)])
theorem t11626_ok : checkTreeNode 11 72 7 [1,0,0,4,5,3,0,6,0,2] [] [] t11626 = true := by
  dsimp only [t11626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28058_ok,t28059_ok,t28060_ok,t28061_ok,t28062_ok]
  decide +kernel
def t11625 : CertTree := (.conflictDup 3 5 5 7)
theorem t11625_ok : checkTreeNode 11 72 7 [1,0,0,4,5,3,6,0,0,2] [] [] t11625 = true := by
  decide +kernel
def t11624 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11624_ok : checkTreeNode 11 72 7 [1,0,6,4,5,3,0,0,0,2] [] [] t11624 = true := by
  decide +kernel
def t11623 : CertTree := (.advance 0 2 t28057)
theorem t11623_ok : checkTreeNode 11 72 7 [1,6,0,4,5,3,0,0,0,2] [] [] t11623 = true := by
  dsimp only [t11623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28057_ok]
  decide +kernel
def t11622 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11622_ok : checkTreeNode 11 72 7 [1,0,0,4,5,3,0,0,0,2] [6] [] t11622 = true := by
  decide +kernel
def t11621 : CertTree := (.branch false t28052 [(1,t28053),(4,t28054),(6,t28055),(7,t28056)])
theorem t11621_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,0,6,2] [] [] t11621 = true := by
  dsimp only [t11621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28052_ok,t28053_ok,t28054_ok,t28055_ok,t28056_ok]
  decide +kernel
def t11620 : CertTree := (.branch false t28047 [(1,t28048),(4,t28049),(6,t28050),(8,t28051)])
theorem t11620_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,6,0,2] [] [] t11620 = true := by
  dsimp only [t11620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28047_ok,t28048_ok,t28049_ok,t28050_ok,t28051_ok]
  decide +kernel
def t11619 : CertTree := (.conflictDup 2 4 5 7)
theorem t11619_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,6,0,0,2] [] [] t11619 = true := by
  decide +kernel
def t11618 : CertTree := (.conflictDup 2 4 4 6)
theorem t11618_ok : checkTreeNode 11 72 7 [1,0,5,4,6,3,0,0,0,2] [] [] t11618 = true := by
  decide +kernel
def t11617 : CertTree := (.dual 10001 [(1667,p 0x2aaa241cc3462902946),(1666,p 0x5513c7398294a)] [])
theorem t11617_ok : checkTreeNode 11 72 7 [1,6,5,4,0,3,0,0,0,2] [] [] t11617 = true := by
  decide +kernel
def t11616 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11616_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,0,0,2] [6] [] t11616 = true := by
  decide +kernel
def t3680 : CertTree := (.branch false t11634 [(1,t11635),(2,t11636),(4,t11637),(6,t11638),(8,t11639)])
theorem t3680_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,5,0,2] [] [] t3680 = true := by
  dsimp only [t3680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11634_ok,t11635_ok,t11636_ok,t11637_ok,t11638_ok,t11639_ok]
  decide +kernel
def t3679 : CertTree := (.branch false t11628 [(1,t11629),(2,t11630),(4,t11631),(7,t11632),(8,t11633)])
theorem t3679_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,5,0,0,2] [] [] t3679 = true := by
  dsimp only [t3679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11628_ok,t11629_ok,t11630_ok,t11631_ok,t11632_ok,t11633_ok]
  decide +kernel
def t3678 : CertTree := (.branch false t11622 [(1,t11623),(2,t11624),(6,t11625),(7,t11626),(8,t11627)])
theorem t3678_ok : checkTreeNode 11 72 6 [1,0,0,4,5,3,0,0,0,2] [] [] t3678 = true := by
  dsimp only [t3678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11622_ok,t11623_ok,t11624_ok,t11625_ok,t11626_ok,t11627_ok]
  decide +kernel
def t3677 : CertTree := (.branch false t11616 [(1,t11617),(4,t11618),(6,t11619),(7,t11620),(8,t11621)])
theorem t3677_ok : checkTreeNode 11 72 6 [1,0,5,4,0,3,0,0,0,2] [] [] t3677 = true := by
  dsimp only [t3677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11616_ok,t11617_ok,t11618_ok,t11619_ok,t11620_ok,t11621_ok]
  decide +kernel
end Pure11L72
