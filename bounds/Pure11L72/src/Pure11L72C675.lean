import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228709 : CertTree := (.conflictDup 0 3 7 10)
theorem t228709_ok : checkTreeNode 11 72 17 [1,4,16,9,6,2,12,11,7,3] [13] [] t228709 = true := by
  decide +kernel
def t228708 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228708_ok : checkTreeNode 11 72 17 [1,4,0,9,6,2,12,11,7,3] [16,13] [] t228708 = true := by
  decide +kernel
def t228707 : CertTree := (.conflictDup 2 4 7 10)
theorem t228707_ok : checkTreeNode 11 72 17 [1,4,16,7,6,2,10,9,11,3] [] [] t228707 = true := by
  decide +kernel
def t228706 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228706_ok : checkTreeNode 11 72 17 [1,4,0,7,6,2,10,9,11,3] [16] [] t228706 = true := by
  decide +kernel
def t228705 : CertTree := (.conflictDup 3 5 7 9)
theorem t228705_ok : checkTreeNode 11 72 17 [1,4,8,6,16,2,9,15,7,3] [] [] t228705 = true := by
  decide +kernel
def t228704 : CertTree := (.dual 1 [] [])
theorem t228704_ok : checkTreeNode 11 72 17 [1,4,8,6,0,2,9,15,7,3] [16] [] t228704 = true := by
  decide +kernel
def t228703 : CertTree := (.conflictDup 4 7 7 10)
theorem t228703_ok : checkTreeNode 11 72 17 [1,4,8,6,15,2,9,16,7,3] [] [] t228703 = true := by
  decide +kernel
def t228702 : CertTree := (.dual 1 [] [])
theorem t228702_ok : checkTreeNode 11 72 17 [1,4,8,6,15,2,9,0,7,3] [16] [] t228702 = true := by
  decide +kernel
def t226236 : CertTree := (.branch false t228708 [(2,t228709)])
theorem t226236_ok : checkTreeNode 11 72 16 [1,4,0,9,6,2,12,11,7,3] [13] [] t226236 = true := by
  dsimp only [t226236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228708_ok,t228709_ok]
  decide +kernel
def t226235 : CertTree := (.branch false t228706 [(2,t228707)])
theorem t226235_ok : checkTreeNode 11 72 16 [1,4,0,7,6,2,10,9,11,3] [] [] t226235 = true := by
  dsimp only [t226235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228706_ok,t228707_ok]
  decide +kernel
def t226234 : CertTree := (.branch false t228704 [(4,t228705)])
theorem t226234_ok : checkTreeNode 11 72 16 [1,4,8,6,0,2,9,15,7,3] [] [] t226234 = true := by
  dsimp only [t226234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228704_ok,t228705_ok]
  decide +kernel
def t226233 : CertTree := (.branch false t228702 [(7,t228703)])
theorem t226233_ok : checkTreeNode 11 72 16 [1,4,8,6,15,2,9,0,7,3] [] [] t226233 = true := by
  dsimp only [t226233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228702_ok,t228703_ok]
  decide +kernel
def t226232 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t226232_ok : checkTreeNode 11 72 16 [1,4,8,6,0,2,9,0,7,3] [15] [] t226232 = true := by
  decide +kernel
def t226231 : CertTree := (.conflictDup 2 4 7 9)
theorem t226231_ok : checkTreeNode 11 72 16 [1,4,15,6,10,2,7,13,8,3] [14] [] t226231 = true := by
  decide +kernel
def t226230 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226230_ok : checkTreeNode 11 72 16 [1,4,0,6,10,2,7,13,8,3] [15,14] [] t226230 = true := by
  decide +kernel
def t221275 : CertTree := (.advance 3 5 t226236)
theorem t221275_ok : checkTreeNode 11 72 15 [1,4,0,9,6,2,12,11,7,3] [13] [] t221275 = true := by
  dsimp only [t221275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226236_ok]
  decide +kernel
def t221274 : CertTree := (.conflictDup 0 4 6 10)
theorem t221274_ok : checkTreeNode 11 72 15 [1,4,12,14,6,2,7,11,10,3] [] [] t221274 = true := by
  decide +kernel
def t221273 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221273_ok : checkTreeNode 11 72 15 [1,4,12,0,6,2,7,11,10,3] [14] [] t221273 = true := by
  decide +kernel
def t221272 : CertTree := (.advance 3 6 t226235)
theorem t221272_ok : checkTreeNode 11 72 15 [1,4,0,7,6,2,10,9,11,3] [] [] t221272 = true := by
  dsimp only [t221272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226235_ok]
  decide +kernel
def t221271 : CertTree := (.conflictDup 4 7 7 10)
theorem t221271_ok : checkTreeNode 11 72 15 [1,4,7,0,6,2,14,9,10,3] [] [] t221271 = true := by
  decide +kernel
def t221270 : CertTree := (.conflictDup 3 6 7 10)
theorem t221270_ok : checkTreeNode 11 72 15 [1,4,7,14,6,2,0,9,10,3] [] [] t221270 = true := by
  decide +kernel
def t221269 : CertTree := (.dual 1 [] [])
theorem t221269_ok : checkTreeNode 11 72 15 [1,4,7,0,6,2,0,9,10,3] [14] [] t221269 = true := by
  decide +kernel
def t221268 : CertTree := (.branch false t226232 [(4,t226233),(7,t226234)])
theorem t221268_ok : checkTreeNode 11 72 15 [1,4,8,6,0,2,9,0,7,3] [] [] t221268 = true := by
  dsimp only [t221268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226232_ok,t226233_ok,t226234_ok]
  decide +kernel
def t221267 : CertTree := (.conflictDup 1 4 7 10)
theorem t221267_ok : checkTreeNode 11 72 15 [1,4,14,6,10,2,7,13,8,3] [] [] t221267 = true := by
  decide +kernel
def t221266 : CertTree := (.branch false t226230 [(2,t226231)])
theorem t221266_ok : checkTreeNode 11 72 15 [1,4,0,6,10,2,7,13,8,3] [14] [] t221266 = true := by
  dsimp only [t221266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226230_ok,t226231_ok]
  decide +kernel
def t221265 : CertTree := (.conflictDup 3 7 7 10)
theorem t221265_ok : checkTreeNode 11 72 15 [1,4,0,6,7,2,10,14,8,3] [] [] t221265 = true := by
  decide +kernel
def t221264 : CertTree := (.conflictDup 0 3 4 7)
theorem t221264_ok : checkTreeNode 11 72 15 [1,4,14,6,7,2,10,0,8,3] [] [] t221264 = true := by
  decide +kernel
def t221263 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221263_ok : checkTreeNode 11 72 15 [1,4,0,6,7,2,10,0,8,3] [14] [] t221263 = true := by
  decide +kernel
def t209846 : CertTree := (.conflictDup 3 5 7 9)
theorem t209846_ok : checkTreeNode 11 72 14 [1,4,0,13,6,2,9,12,7,3] [] [] t209846 = true := by
  decide +kernel
def t209845 : CertTree := (.conflictDup 1 3 4 7)
theorem t209845_ok : checkTreeNode 11 72 14 [1,4,13,0,6,2,9,12,7,3] [] [] t209845 = true := by
  decide +kernel
def t209844 : CertTree := (.dual 1 [] [])
theorem t209844_ok : checkTreeNode 11 72 14 [1,4,0,0,6,2,9,12,7,3] [13] [] t209844 = true := by
  decide +kernel
def t209843 : CertTree := (.conflictDup 3 6 7 9)
theorem t209843_ok : checkTreeNode 11 72 14 [1,4,0,12,6,2,9,13,7,3] [] [] t209843 = true := by
  decide +kernel
def t209842 : CertTree := (.conflictDup 1 3 4 7)
theorem t209842_ok : checkTreeNode 11 72 14 [1,4,13,12,6,2,9,0,7,3] [] [] t209842 = true := by
  decide +kernel
def t209841 : CertTree := (.dual 1 [] [])
theorem t209841_ok : checkTreeNode 11 72 14 [1,4,0,12,6,2,9,0,7,3] [13] [] t209841 = true := by
  decide +kernel
def t209840 : CertTree := (.conflictDup 0 3 7 9)
theorem t209840_ok : checkTreeNode 11 72 14 [1,4,13,9,6,2,12,11,7,3] [] [] t209840 = true := by
  decide +kernel
def t209839 : CertTree := (.advance 5 7 t221275)
theorem t209839_ok : checkTreeNode 11 72 14 [1,4,0,9,6,2,12,11,7,3] [13] [] t209839 = true := by
  dsimp only [t209839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221275_ok]
  decide +kernel
def t209838 : CertTree := (.branch false t221273 [(3,t221274)])
theorem t209838_ok : checkTreeNode 11 72 14 [1,4,12,0,6,2,7,11,10,3] [] [] t209838 = true := by
  dsimp only [t209838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221273_ok,t221274_ok]
  decide +kernel
def t209837 : CertTree := (.conflictDup 2 5 6 10)
theorem t209837_ok : checkTreeNode 11 72 14 [1,4,13,12,6,2,7,10,11,3] [] [] t209837 = true := by
  decide +kernel
def t209836 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209836_ok : checkTreeNode 11 72 14 [1,4,0,12,6,2,7,10,11,3] [13] [] t209836 = true := by
  decide +kernel
def t209835 : CertTree := (.conflictDup 2 4 7 9)
theorem t209835_ok : checkTreeNode 11 72 14 [1,4,13,10,6,2,7,12,11,3] [] [] t209835 = true := by
  decide +kernel
def t209834 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209834_ok : checkTreeNode 11 72 14 [1,4,0,10,6,2,7,12,11,3] [13] [] t209834 = true := by
  decide +kernel
def t209833 : CertTree := (.advance 8 10 t221272)
theorem t209833_ok : checkTreeNode 11 72 14 [1,4,0,7,6,2,10,9,11,3] [] [] t209833 = true := by
  dsimp only [t209833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221272_ok]
  decide +kernel
def t209832 : CertTree := (.branch false t221269 [(3,t221270),(6,t221271)])
theorem t209832_ok : checkTreeNode 11 72 14 [1,4,7,0,6,2,0,9,10,3] [] [] t209832 = true := by
  dsimp only [t209832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221269_ok,t221270_ok,t221271_ok]
  decide +kernel
def t209831 : CertTree := (.advance 2 4 t221268)
theorem t209831_ok : checkTreeNode 11 72 14 [1,4,8,6,0,2,9,0,7,3] [] [] t209831 = true := by
  dsimp only [t209831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221268_ok]
  decide +kernel
def t209830 : CertTree := (.branch false t221266 [(2,t221267)])
theorem t209830_ok : checkTreeNode 11 72 14 [1,4,0,6,10,2,7,13,8,3] [] [] t209830 = true := by
  dsimp only [t209830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221266_ok,t221267_ok]
  decide +kernel
def t209829 : CertTree := (.conflictDup 2 4 4 7)
theorem t209829_ok : checkTreeNode 11 72 14 [1,4,13,6,10,2,7,0,8,3] [] [] t209829 = true := by
  decide +kernel
def t209828 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t209828_ok : checkTreeNode 11 72 14 [1,4,0,6,10,2,7,0,8,3] [13] [] t209828 = true := by
  decide +kernel
def t209827 : CertTree := (.branch false t221263 [(2,t221264),(7,t221265)])
theorem t209827_ok : checkTreeNode 11 72 14 [1,4,0,6,7,2,10,0,8,3] [] [] t209827 = true := by
  dsimp only [t209827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221263_ok,t221264_ok,t221265_ok]
  decide +kernel
def t187671 : CertTree := (.branch false t209844 [(2,t209845),(3,t209846)])
theorem t187671_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,9,12,7,3] [] [] t187671 = true := by
  dsimp only [t187671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209844_ok,t209845_ok,t209846_ok]
  decide +kernel
def t187670 : CertTree := (.branch false t209841 [(2,t209842),(7,t209843)])
theorem t187670_ok : checkTreeNode 11 72 13 [1,4,0,12,6,2,9,0,7,3] [] [] t187670 = true := by
  dsimp only [t187670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209841_ok,t209842_ok,t209843_ok]
  decide +kernel
def t187669 : CertTree := (.conflictDup 0 3 4 7)
theorem t187669_ok : checkTreeNode 11 72 13 [1,4,12,0,6,2,9,0,7,3] [] [] t187669 = true := by
  decide +kernel
def t187668 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t187668_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,9,0,7,3] [12] [] t187668 = true := by
  decide +kernel
def t187667 : CertTree := (.branch false t209839 [(2,t209840)])
theorem t187667_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,12,11,7,3] [] [] t187667 = true := by
  dsimp only [t187667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209839_ok,t209840_ok]
  decide +kernel
def t187666 : CertTree := (.conflictDup 2 4 7 10)
theorem t187666_ok : checkTreeNode 11 72 13 [1,4,12,9,6,2,0,11,7,3] [] [] t187666 = true := by
  decide +kernel
def t187665 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t187665_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,0,11,7,3] [12] [] t187665 = true := by
  decide +kernel
def t187664 : CertTree := (.conflictDup 4 7 7 9)
theorem t187664_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,11,12,7,3] [] [] t187664 = true := by
  decide +kernel
def t187663 : CertTree := (.conflictDup 0 3 3 6)
theorem t187663_ok : checkTreeNode 11 72 13 [1,4,12,9,6,2,11,0,7,3] [] [] t187663 = true := by
  decide +kernel
def t187662 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t187662_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,11,0,7,3] [12] [] t187662 = true := by
  decide +kernel
def t187661 : CertTree := (.conflictDup 0 3 5 7)
theorem t187661_ok : checkTreeNode 11 72 13 [1,4,9,0,6,2,12,11,7,3] [] [] t187661 = true := by
  decide +kernel
def t187660 : CertTree := (.conflictDup 2 4 7 10)
theorem t187660_ok : checkTreeNode 11 72 13 [1,4,9,12,6,2,0,11,7,3] [] [] t187660 = true := by
  decide +kernel
def t187659 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t187659_ok : checkTreeNode 11 72 13 [1,4,9,0,6,2,0,11,7,3] [12] [] t187659 = true := by
  decide +kernel
def t187658 : CertTree := (.conflictDup 3 6 7 9)
theorem t187658_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,0,12,7,3] [] [] t187658 = true := by
  decide +kernel
def t187657 : CertTree := (.conflictDup 0 3 5 7)
theorem t187657_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,12,0,7,3] [] [] t187657 = true := by
  decide +kernel
def t187656 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t187656_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,0,0,7,3] [12] [] t187656 = true := by
  decide +kernel
def t187655 : CertTree := (.conflictDup 0 3 8 10)
theorem t187655_ok : checkTreeNode 11 72 13 [1,4,10,0,6,2,9,7,12,3] [] [] t187655 = true := by
  decide +kernel
def t187654 : CertTree := (.conflictDup 3 5 5 8)
theorem t187654_ok : checkTreeNode 11 72 13 [1,4,10,12,6,2,9,7,0,3] [] [] t187654 = true := by
  decide +kernel
def t187653 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t187653_ok : checkTreeNode 11 72 13 [1,4,10,0,6,2,9,7,0,3] [12] [] t187653 = true := by
  decide +kernel
def t187652 : CertTree := (.conflictDup 3 5 6 8)
theorem t187652_ok : checkTreeNode 11 72 13 [1,4,0,12,6,2,7,11,10,3] [] [] t187652 = true := by
  decide +kernel
def t187651 : CertTree := (.advance 8 10 t209838)
theorem t187651_ok : checkTreeNode 11 72 13 [1,4,12,0,6,2,7,11,10,3] [] [] t187651 = true := by
  dsimp only [t187651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209838_ok]
  decide +kernel
def t187650 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187650_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,7,11,10,3] [12] [] t187650 = true := by
  decide +kernel
def t187649 : CertTree := (.conflictDup 3 6 6 8)
theorem t187649_ok : checkTreeNode 11 72 13 [1,4,0,11,6,2,7,12,10,3] [] [] t187649 = true := by
  decide +kernel
def t187648 : CertTree := (.conflictDup 0 3 3 5)
theorem t187648_ok : checkTreeNode 11 72 13 [1,4,12,11,6,2,7,0,10,3] [] [] t187648 = true := by
  decide +kernel
def t187647 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187647_ok : checkTreeNode 11 72 13 [1,4,0,11,6,2,7,0,10,3] [12] [] t187647 = true := by
  decide +kernel
def t187646 : CertTree := (.branch false t209836 [(2,t209837)])
theorem t187646_ok : checkTreeNode 11 72 13 [1,4,0,12,6,2,7,10,11,3] [] [] t187646 = true := by
  dsimp only [t187646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209836_ok,t209837_ok]
  decide +kernel
def t187645 : CertTree := (.conflictDup 0 3 6 8)
theorem t187645_ok : checkTreeNode 11 72 13 [1,4,12,0,6,2,7,10,11,3] [] [] t187645 = true := by
  decide +kernel
def t187644 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187644_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,7,10,11,3] [12] [] t187644 = true := by
  decide +kernel
def t187643 : CertTree := (.branch false t209834 [(2,t209835)])
theorem t187643_ok : checkTreeNode 11 72 13 [1,4,0,10,6,2,7,12,11,3] [] [] t187643 = true := by
  dsimp only [t187643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209834_ok,t209835_ok]
  decide +kernel
def t187642 : CertTree := (.conflictDup 1 3 3 5)
theorem t187642_ok : checkTreeNode 11 72 13 [1,4,12,10,6,2,7,0,11,3] [] [] t187642 = true := by
  decide +kernel
def t187641 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187641_ok : checkTreeNode 11 72 13 [1,4,0,10,6,2,7,0,11,3] [12] [] t187641 = true := by
  decide +kernel
def t187640 : CertTree := (.advance 3 5 t209833)
theorem t187640_ok : checkTreeNode 11 72 13 [1,4,0,7,6,2,10,9,11,3] [] [] t187640 = true := by
  dsimp only [t187640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209833_ok]
  decide +kernel
def t187639 : CertTree := (.conflictDup 3 6 8 10)
theorem t187639_ok : checkTreeNode 11 72 13 [1,4,0,7,6,2,9,10,12,3] [] [] t187639 = true := by
  decide +kernel
def t187638 : CertTree := (.conflictDup 2 4 6 8)
theorem t187638_ok : checkTreeNode 11 72 13 [1,4,12,7,6,2,9,10,0,3] [] [] t187638 = true := by
  decide +kernel
def t187637 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187637_ok : checkTreeNode 11 72 13 [1,4,0,7,6,2,9,10,0,3] [12] [] t187637 = true := by
  decide +kernel
def t187636 : CertTree := (.advance 8 10 t209832)
theorem t187636_ok : checkTreeNode 11 72 13 [1,4,7,0,6,2,0,9,10,3] [] [] t187636 = true := by
  dsimp only [t187636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209832_ok]
  decide +kernel
def t187635 : CertTree := (.conflictDup 3 5 7 10)
theorem t187635_ok : checkTreeNode 11 72 13 [1,4,0,6,12,2,9,8,7,3] [] [] t187635 = true := by
  decide +kernel
def t187634 : CertTree := (.conflictDup 2 4 7 10)
theorem t187634_ok : checkTreeNode 11 72 13 [1,4,12,6,0,2,9,8,7,3] [] [] t187634 = true := by
  decide +kernel
def t187633 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187633_ok : checkTreeNode 11 72 13 [1,4,0,6,0,2,9,8,7,3] [12] [] t187633 = true := by
  decide +kernel
def t187632 : CertTree := (.advance 0 3 t209831)
theorem t187632_ok : checkTreeNode 11 72 13 [1,4,8,6,0,2,9,0,7,3] [] [] t187632 = true := by
  dsimp only [t187632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209831_ok]
  decide +kernel
def t187631 : CertTree := (.conflictDup 4 7 7 10)
theorem t187631_ok : checkTreeNode 11 72 13 [1,4,0,6,12,2,7,10,8,3] [] [] t187631 = true := by
  decide +kernel
def t187630 : CertTree := (.conflictDup 2 4 7 9)
theorem t187630_ok : checkTreeNode 11 72 13 [1,4,12,6,0,2,7,10,8,3] [] [] t187630 = true := by
  decide +kernel
def t187629 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187629_ok : checkTreeNode 11 72 13 [1,4,0,6,0,2,7,10,8,3] [12] [] t187629 = true := by
  decide +kernel
def t187628 : CertTree := (.branch false t209828 [(2,t209829),(7,t209830)])
theorem t187628_ok : checkTreeNode 11 72 13 [1,4,0,6,10,2,7,0,8,3] [] [] t187628 = true := by
  dsimp only [t187628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209828_ok,t209829_ok,t209830_ok]
  decide +kernel
def t187627 : CertTree := (.conflictDup 1 4 7 9)
theorem t187627_ok : checkTreeNode 11 72 13 [1,4,10,6,0,2,7,12,8,3] [] [] t187627 = true := by
  decide +kernel
def t187626 : CertTree := (.conflictDup 0 4 4 7)
theorem t187626_ok : checkTreeNode 11 72 13 [1,4,10,6,12,2,7,0,8,3] [] [] t187626 = true := by
  decide +kernel
def t187625 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t187625_ok : checkTreeNode 11 72 13 [1,4,10,6,0,2,7,0,8,3] [12] [] t187625 = true := by
  decide +kernel
def t187624 : CertTree := (.conflictDup 3 7 7 9)
theorem t187624_ok : checkTreeNode 11 72 13 [1,4,0,6,8,2,7,11,12,3] [] [] t187624 = true := by
  decide +kernel
def t187623 : CertTree := (.conflictDup 2 4 6 8)
theorem t187623_ok : checkTreeNode 11 72 13 [1,4,12,6,8,2,7,11,0,3] [] [] t187623 = true := by
  decide +kernel
def t187622 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187622_ok : checkTreeNode 11 72 13 [1,4,0,6,8,2,7,11,0,3] [12] [] t187622 = true := by
  decide +kernel
def t187621 : CertTree := (.conflictDup 4 7 7 10)
theorem t187621_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,12,10,8,3] [] [] t187621 = true := by
  decide +kernel
def t187620 : CertTree := (.conflictDup 2 4 7 9)
theorem t187620_ok : checkTreeNode 11 72 13 [1,4,12,6,7,2,0,10,8,3] [] [] t187620 = true := by
  decide +kernel
def t187619 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t187619_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,0,10,8,3] [12] [] t187619 = true := by
  decide +kernel
def t187618 : CertTree := (.advance 3 5 t209827)
theorem t187618_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,10,0,8,3] [] [] t187618 = true := by
  dsimp only [t187618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209827_ok]
  decide +kernel
def t187617 : CertTree := (.conflictDup 3 7 7 9)
theorem t187617_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,8,12,11,3] [] [] t187617 = true := by
  decide +kernel
def t187616 : CertTree := (.conflictDup 0 3 4 7)
theorem t187616_ok : checkTreeNode 11 72 13 [1,4,12,6,7,2,8,0,11,3] [] [] t187616 = true := by
  decide +kernel
def t187615 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187615_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,8,0,11,3] [12] [] t187615 = true := by
  decide +kernel
def t187614 : CertTree := (.conflictDup 3 6 8 10)
theorem t187614_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,8,11,12,3] [] [] t187614 = true := by
  decide +kernel
def t187613 : CertTree := (.conflictDup 0 3 4 7)
theorem t187613_ok : checkTreeNode 11 72 13 [1,4,12,6,7,2,8,11,0,3] [] [] t187613 = true := by
  decide +kernel
def t187612 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187612_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,8,11,0,3] [12] [] t187612 = true := by
  decide +kernel
def t156756 : CertTree := (.conflictDup 4 7 7 10)
theorem t156756_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,11,9,7,3] [] [] t156756 = true := by
  decide +kernel
def t156755 : CertTree := (.conflictDup 3 6 7 10)
theorem t156755_ok : checkTreeNode 11 72 12 [1,4,0,11,6,2,0,9,7,3] [] [] t156755 = true := by
  decide +kernel
def t156754 : CertTree := (.conflictDup 0 3 7 9)
theorem t156754_ok : checkTreeNode 11 72 12 [1,4,11,0,6,2,0,9,7,3] [] [] t156754 = true := by
  decide +kernel
def t156753 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t156753_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,0,9,7,3] [11] [] t156753 = true := by
  decide +kernel
def t156752 : CertTree := (.branch false t187668 [(2,t187669),(3,t187670),(7,t187671)])
theorem t156752_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,9,0,7,3] [] [] t156752 = true := by
  dsimp only [t156752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187668_ok,t187669_ok,t187670_ok,t187671_ok]
  decide +kernel
def t156751 : CertTree := (.branch false t187665 [(2,t187666),(6,t187667)])
theorem t156751_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,0,11,7,3] [] [] t156751 = true := by
  dsimp only [t156751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187665_ok,t187666_ok,t187667_ok]
  decide +kernel
def t156750 : CertTree := (.branch false t187662 [(2,t187663),(7,t187664)])
theorem t156750_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,11,0,7,3] [] [] t156750 = true := by
  dsimp only [t156750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187662_ok,t187663_ok,t187664_ok]
  decide +kernel
def t156749 : CertTree := (.conflictDup 1 3 3 5)
theorem t156749_ok : checkTreeNode 11 72 12 [1,4,11,9,6,2,0,0,7,3] [] [] t156749 = true := by
  decide +kernel
def t156748 : CertTree := (.dual 10005 [(556,p 0x2aa94730a39439c834618830c2),(555,p 0x153c739839ca1c318818c2),(556,p 0xa9e39cc1c318818c2)] [])
theorem t156748_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,0,0,7,3] [11] [] t156748 = true := by
  decide +kernel
def t156747 : CertTree := (.branch false t187659 [(3,t187660),(6,t187661)])
theorem t156747_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,0,11,7,3] [] [] t156747 = true := by
  dsimp only [t156747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187659_ok,t187660_ok,t187661_ok]
  decide +kernel
def t156746 : CertTree := (.conflictDup 1 3 5 7)
theorem t156746_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,11,0,7,3] [] [] t156746 = true := by
  decide +kernel
def t156745 : CertTree := (.branch false t187656 [(6,t187657),(7,t187658)])
theorem t156745_ok : checkTreeNode 11 72 12 [1,4,9,11,6,2,0,0,7,3] [] [] t156745 = true := by
  dsimp only [t156745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187656_ok,t187657_ok,t187658_ok]
  decide +kernel
def t156744 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t156744_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,0,0,7,3] [11] [] t156744 = true := by
  decide +kernel
def t156743 : CertTree := (.conflictDup 4 7 7 10)
theorem t156743_ok : checkTreeNode 11 72 12 [1,4,10,0,6,2,11,7,9,3] [] [] t156743 = true := by
  decide +kernel
def t156742 : CertTree := (.conflictDup 3 6 7 10)
theorem t156742_ok : checkTreeNode 11 72 12 [1,4,10,11,6,2,0,7,9,3] [] [] t156742 = true := by
  decide +kernel
def t156741 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t156741_ok : checkTreeNode 11 72 12 [1,4,10,0,6,2,0,7,9,3] [11] [] t156741 = true := by
  decide +kernel
def t156740 : CertTree := (.branch false t187653 [(3,t187654),(8,t187655)])
theorem t156740_ok : checkTreeNode 11 72 12 [1,4,10,0,6,2,9,7,0,3] [] [] t156740 = true := by
  dsimp only [t156740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187653_ok,t187654_ok,t187655_ok]
  decide +kernel
def t156739 : CertTree := (.conflictDup 0 3 8 10)
theorem t156739_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,10,7,11,3] [] [] t156739 = true := by
  decide +kernel
def t156738 : CertTree := (.conflictDup 3 5 6 8)
theorem t156738_ok : checkTreeNode 11 72 12 [1,4,9,11,6,2,10,7,0,3] [] [] t156738 = true := by
  decide +kernel
def t156737 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t156737_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,10,7,0,3] [11] [] t156737 = true := by
  decide +kernel
def t156736 : CertTree := (.conflictDup 0 3 8 10)
theorem t156736_ok : checkTreeNode 11 72 12 [1,4,9,10,6,2,0,7,11,3] [] [] t156736 = true := by
  decide +kernel
def t156735 : CertTree := (.conflictDup 3 6 6 8)
theorem t156735_ok : checkTreeNode 11 72 12 [1,4,9,10,6,2,11,7,0,3] [] [] t156735 = true := by
  decide +kernel
def t156734 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t156734_ok : checkTreeNode 11 72 12 [1,4,9,10,6,2,0,7,0,3] [11] [] t156734 = true := by
  decide +kernel
def t156733 : CertTree := (.branch false t187650 [(2,t187651),(3,t187652)])
theorem t156733_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,7,11,10,3] [] [] t156733 = true := by
  dsimp only [t156733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187650_ok,t187651_ok,t187652_ok]
  decide +kernel
def t156732 : CertTree := (.branch false t187647 [(2,t187648),(7,t187649)])
theorem t156732_ok : checkTreeNode 11 72 12 [1,4,0,11,6,2,7,0,10,3] [] [] t156732 = true := by
  dsimp only [t156732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187647_ok,t187648_ok,t187649_ok]
  decide +kernel
def t156731 : CertTree := (.conflictDup 1 3 4 7)
theorem t156731_ok : checkTreeNode 11 72 12 [1,4,11,0,6,2,7,0,10,3] [] [] t156731 = true := by
  decide +kernel
def t156730 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t156730_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,7,0,10,3] [11] [] t156730 = true := by
  decide +kernel
def t156729 : CertTree := (.branch false t187644 [(2,t187645),(3,t187646)])
theorem t156729_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,7,10,11,3] [] [] t156729 = true := by
  dsimp only [t156729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187644_ok,t187645_ok,t187646_ok]
  decide +kernel
def t156728 : CertTree := (.conflictDup 3 5 6 8)
theorem t156728_ok : checkTreeNode 11 72 12 [1,4,0,11,6,2,7,10,0,3] [] [] t156728 = true := by
  decide +kernel
def t156727 : CertTree := (.conflictDup 1 3 4 7)
theorem t156727_ok : checkTreeNode 11 72 12 [1,4,11,0,6,2,7,10,0,3] [] [] t156727 = true := by
  decide +kernel
def t156726 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156726_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,7,10,0,3] [11] [] t156726 = true := by
  decide +kernel
def t156725 : CertTree := (.branch false t187641 [(2,t187642),(7,t187643)])
theorem t156725_ok : checkTreeNode 11 72 12 [1,4,0,10,6,2,7,0,11,3] [] [] t156725 = true := by
  dsimp only [t156725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187641_ok,t187642_ok,t187643_ok]
  decide +kernel
def t156724 : CertTree := (.conflictDup 3 6 6 8)
theorem t156724_ok : checkTreeNode 11 72 12 [1,4,0,10,6,2,7,11,0,3] [] [] t156724 = true := by
  decide +kernel
def t156723 : CertTree := (.conflictDup 1 3 4 7)
theorem t156723_ok : checkTreeNode 11 72 12 [1,4,11,10,6,2,7,0,0,3] [] [] t156723 = true := by
  decide +kernel
def t156722 : CertTree := (.dual 15 [(1,p 0x555290714830a41442083c718838c2)] [])
theorem t156722_ok : checkTreeNode 11 72 12 [1,4,0,10,6,2,7,0,0,3] [11] [] t156722 = true := by
  decide +kernel
def t156721 : CertTree := (.conflictDup 4 7 7 9)
theorem t156721_ok : checkTreeNode 11 72 12 [1,4,0,7,6,2,11,10,9,3] [] [] t156721 = true := by
  decide +kernel
def t156720 : CertTree := (.conflictDup 1 4 7 10)
theorem t156720_ok : checkTreeNode 11 72 12 [1,4,11,7,6,2,0,10,9,3] [] [] t156720 = true := by
  decide +kernel
def t156719 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t156719_ok : checkTreeNode 11 72 12 [1,4,0,7,6,2,0,10,9,3] [11] [] t156719 = true := by
  decide +kernel
def t156718 : CertTree := (.advance 5 7 t187640)
theorem t156718_ok : checkTreeNode 11 72 12 [1,4,0,7,6,2,10,9,11,3] [] [] t156718 = true := by
  dsimp only [t156718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187640_ok]
  decide +kernel
def t156717 : CertTree := (.conflictDup 2 4 4 7)
theorem t156717_ok : checkTreeNode 11 72 12 [1,4,11,7,6,2,10,9,0,3] [] [] t156717 = true := by
  decide +kernel
def t156716 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156716_ok : checkTreeNode 11 72 12 [1,4,0,7,6,2,10,9,0,3] [11] [] t156716 = true := by
  decide +kernel
def t156715 : CertTree := (.branch false t187637 [(2,t187638),(8,t187639)])
theorem t156715_ok : checkTreeNode 11 72 12 [1,4,0,7,6,2,9,10,0,3] [] [] t156715 = true := by
  dsimp only [t156715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187637_ok,t187638_ok,t187639_ok]
  decide +kernel
def t156714 : CertTree := (.advance 0 3 t187636)
theorem t156714_ok : checkTreeNode 11 72 12 [1,4,7,0,6,2,0,9,10,3] [] [] t156714 = true := by
  dsimp only [t156714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187636_ok]
  decide +kernel
def t156713 : CertTree := (.branch false t187633 [(2,t187634),(4,t187635)])
theorem t156713_ok : checkTreeNode 11 72 12 [1,4,0,6,0,2,9,8,7,3] [] [] t156713 = true := by
  dsimp only [t156713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187633_ok,t187634_ok,t187635_ok]
  decide +kernel
def t156712 : CertTree := (.advance 1 3 t187632)
theorem t156712_ok : checkTreeNode 11 72 12 [1,4,8,6,0,2,9,0,7,3] [] [] t156712 = true := by
  dsimp only [t156712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187632_ok]
  decide +kernel
def t156711 : CertTree := (.conflictDup 3 6 7 10)
theorem t156711_ok : checkTreeNode 11 72 12 [1,4,0,6,11,2,8,7,9,3] [] [] t156711 = true := by
  decide +kernel
def t156710 : CertTree := (.conflictDup 0 3 7 9)
theorem t156710_ok : checkTreeNode 11 72 12 [1,4,11,6,0,2,8,7,9,3] [] [] t156710 = true := by
  decide +kernel
def t156709 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156709_ok : checkTreeNode 11 72 12 [1,4,0,6,0,2,8,7,9,3] [11] [] t156709 = true := by
  decide +kernel
def t156708 : CertTree := (.branch false t187629 [(2,t187630),(4,t187631)])
theorem t156708_ok : checkTreeNode 11 72 12 [1,4,0,6,0,2,7,10,8,3] [] [] t156708 = true := by
  dsimp only [t156708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187629_ok,t187630_ok,t187631_ok]
  decide +kernel
def t156707 : CertTree := (.advance 4 6 t187628)
theorem t156707_ok : checkTreeNode 11 72 12 [1,4,0,6,10,2,7,0,8,3] [] [] t156707 = true := by
  dsimp only [t156707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187628_ok]
  decide +kernel
def t156706 : CertTree := (.branch false t187625 [(4,t187626),(7,t187627)])
theorem t156706_ok : checkTreeNode 11 72 12 [1,4,10,6,0,2,7,0,8,3] [] [] t156706 = true := by
  dsimp only [t156706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187625_ok,t187626_ok,t187627_ok]
  decide +kernel
def t156705 : CertTree := (.conflictDup 4 6 8 10)
theorem t156705_ok : checkTreeNode 11 72 12 [1,4,0,6,11,2,7,8,10,3] [] [] t156705 = true := by
  decide +kernel
def t156704 : CertTree := (.conflictDup 1 4 7 10)
theorem t156704_ok : checkTreeNode 11 72 12 [1,4,11,6,0,2,7,8,10,3] [] [] t156704 = true := by
  decide +kernel
def t156703 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156703_ok : checkTreeNode 11 72 12 [1,4,0,6,0,2,7,8,10,3] [11] [] t156703 = true := by
  decide +kernel
def t156702 : CertTree := (.conflictDup 4 7 7 9)
theorem t156702_ok : checkTreeNode 11 72 12 [1,4,0,6,10,2,7,8,11,3] [] [] t156702 = true := by
  decide +kernel
def t156701 : CertTree := (.conflictDup 1 3 6 8)
theorem t156701_ok : checkTreeNode 11 72 12 [1,4,11,6,10,2,7,8,0,3] [] [] t156701 = true := by
  decide +kernel
def t156700 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156700_ok : checkTreeNode 11 72 12 [1,4,0,6,10,2,7,8,0,3] [11] [] t156700 = true := by
  decide +kernel
def t156699 : CertTree := (.conflictDup 3 5 8 10)
theorem t156699_ok : checkTreeNode 11 72 12 [1,4,0,6,8,2,7,0,11,3] [] [] t156699 = true := by
  decide +kernel
def t156698 : CertTree := (.branch false t187622 [(2,t187623),(8,t187624)])
theorem t156698_ok : checkTreeNode 11 72 12 [1,4,0,6,8,2,7,11,0,3] [] [] t156698 = true := by
  dsimp only [t156698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187622_ok,t187623_ok,t187624_ok]
  decide +kernel
def t156697 : CertTree := (.conflictDup 2 4 4 7)
theorem t156697_ok : checkTreeNode 11 72 12 [1,4,11,6,8,2,7,0,0,3] [] [] t156697 = true := by
  decide +kernel
def t156696 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t156696_ok : checkTreeNode 11 72 12 [1,4,0,6,8,2,7,0,0,3] [11] [] t156696 = true := by
  decide +kernel
def t156695 : CertTree := (.branch false t187619 [(2,t187620),(6,t187621)])
theorem t156695_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,0,10,8,3] [] [] t156695 = true := by
  dsimp only [t156695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187619_ok,t187620_ok,t187621_ok]
  decide +kernel
def t156694 : CertTree := (.advance 5 7 t187618)
theorem t156694_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,10,0,8,3] [] [] t156694 = true := by
  dsimp only [t156694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187618_ok]
  decide +kernel
def t156693 : CertTree := (.conflictDup 4 7 7 9)
theorem t156693_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,10,8,11,3] [] [] t156693 = true := by
  decide +kernel
def t156692 : CertTree := (.conflictDup 1 3 3 6)
theorem t156692_ok : checkTreeNode 11 72 12 [1,4,11,6,7,2,10,8,0,3] [] [] t156692 = true := by
  decide +kernel
def t156691 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156691_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,10,8,0,3] [11] [] t156691 = true := by
  decide +kernel
def t156690 : CertTree := (.branch false t187615 [(2,t187616),(7,t187617)])
theorem t156690_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,8,0,11,3] [] [] t156690 = true := by
  dsimp only [t156690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187615_ok,t187616_ok,t187617_ok]
  decide +kernel
def t156689 : CertTree := (.branch false t187612 [(2,t187613),(8,t187614)])
theorem t156689_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,8,11,0,3] [] [] t156689 = true := by
  dsimp only [t156689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187612_ok,t187613_ok,t187614_ok]
  decide +kernel
def t156688 : CertTree := (.conflictDup 2 4 4 7)
theorem t156688_ok : checkTreeNode 11 72 12 [1,4,11,6,7,2,8,0,0,3] [] [] t156688 = true := by
  decide +kernel
def t156687 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t156687_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,8,0,0,3] [11] [] t156687 = true := by
  decide +kernel
def t119654 : CertTree := (.branch false t156753 [(2,t156754),(3,t156755),(6,t156756)])
theorem t119654_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,0,9,7,3] [] [] t119654 = true := by
  dsimp only [t119654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156753_ok,t156754_ok,t156755_ok,t156756_ok]
  decide +kernel
def t119653 : CertTree := (.advance 5 7 t156752)
theorem t119653_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,9,0,7,3] [] [] t119653 = true := by
  dsimp only [t119653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156752_ok]
  decide +kernel
def t119652 : CertTree := (.branch false t156748 [(2,t156749),(6,t156750),(7,t156751)])
theorem t119652_ok : checkTreeNode 11 72 11 [1,4,0,9,6,2,0,0,7,3] [] [] t119652 = true := by
  dsimp only [t119652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156748_ok,t156749_ok,t156750_ok,t156751_ok]
  decide +kernel
def t119651 : CertTree := (.branch false t156744 [(3,t156745),(6,t156746),(7,t156747)])
theorem t119651_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,0,7,3] [] [] t119651 = true := by
  dsimp only [t119651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156744_ok,t156745_ok,t156746_ok,t156747_ok]
  decide +kernel
def t119650 : CertTree := (.conflictDup 5 7 8 10)
theorem t119650_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,10,7,9,3] [] [] t119650 = true := by
  decide +kernel
def t119649 : CertTree := (.conflictDup 3 5 7 9)
theorem t119649_ok : checkTreeNode 11 72 11 [1,4,0,10,6,2,0,7,9,3] [] [] t119649 = true := by
  decide +kernel
def t119648 : CertTree := (.branch false t156741 [(3,t156742),(6,t156743)])
theorem t119648_ok : checkTreeNode 11 72 11 [1,4,10,0,6,2,0,7,9,3] [] [] t119648 = true := by
  dsimp only [t119648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156741_ok,t156742_ok,t156743_ok]
  decide +kernel
def t119647 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t119647_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,0,7,9,3] [10] [] t119647 = true := by
  decide +kernel
def t119646 : CertTree := (.conflictDup 4 7 7 9)
theorem t119646_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,9,7,10,3] [] [] t119646 = true := by
  decide +kernel
def t119645 : CertTree := (.conflictDup 3 5 6 8)
theorem t119645_ok : checkTreeNode 11 72 11 [1,4,0,10,6,2,9,7,0,3] [] [] t119645 = true := by
  decide +kernel
def t119644 : CertTree := (.advance 5 7 t156740)
theorem t119644_ok : checkTreeNode 11 72 11 [1,4,10,0,6,2,9,7,0,3] [] [] t119644 = true := by
  dsimp only [t119644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156740_ok]
  decide +kernel
def t119643 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t119643_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,9,7,0,3] [10] [] t119643 = true := by
  decide +kernel
def t119642 : CertTree := (.conflictDup 3 6 7 9)
theorem t119642_ok : checkTreeNode 11 72 11 [1,4,0,9,6,2,0,7,10,3] [] [] t119642 = true := by
  decide +kernel
def t119641 : CertTree := (.conflictDup 3 6 6 8)
theorem t119641_ok : checkTreeNode 11 72 11 [1,4,0,9,6,2,10,7,0,3] [] [] t119641 = true := by
  decide +kernel
def t119640 : CertTree := (.conflictDup 0 3 3 5)
theorem t119640_ok : checkTreeNode 11 72 11 [1,4,10,9,6,2,0,7,0,3] [] [] t119640 = true := by
  decide +kernel
def t119639 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t119639_ok : checkTreeNode 11 72 11 [1,4,0,9,6,2,0,7,0,3] [10] [] t119639 = true := by
  decide +kernel
def t119638 : CertTree := (.conflictDup 1 3 8 10)
theorem t119638_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,7,10,3] [] [] t119638 = true := by
  decide +kernel
def t119637 : CertTree := (.branch false t156737 [(3,t156738),(8,t156739)])
theorem t119637_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,10,7,0,3] [] [] t119637 = true := by
  dsimp only [t119637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156737_ok,t156738_ok,t156739_ok]
  decide +kernel
def t119636 : CertTree := (.branch false t156734 [(6,t156735),(8,t156736)])
theorem t119636_ok : checkTreeNode 11 72 11 [1,4,9,10,6,2,0,7,0,3] [] [] t119636 = true := by
  dsimp only [t119636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156734_ok,t156735_ok,t156736_ok]
  decide +kernel
def t119635 : CertTree := (.dual 10005 [(556,p 0x54a4a0a94730a39478c41862083102),(555,p 0x54a4a078e73073943108),(556,p 0x2a52503c73982908)] [])
theorem t119635_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,7,0,3] [10] [] t119635 = true := by
  decide +kernel
def t119634 : CertTree := (.branch false t156730 [(2,t156731),(3,t156732),(7,t156733)])
theorem t119634_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,7,0,10,3] [] [] t119634 = true := by
  dsimp only [t119634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156730_ok,t156731_ok,t156732_ok,t156733_ok]
  decide +kernel
def t119633 : CertTree := (.branch false t156726 [(2,t156727),(3,t156728),(8,t156729)])
theorem t119633_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,7,10,0,3] [] [] t119633 = true := by
  dsimp only [t119633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156726_ok,t156727_ok,t156728_ok,t156729_ok]
  decide +kernel
def t119632 : CertTree := (.branch false t156722 [(2,t156723),(7,t156724),(8,t156725)])
theorem t119632_ok : checkTreeNode 11 72 11 [1,4,0,10,6,2,7,0,0,3] [] [] t119632 = true := by
  dsimp only [t119632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156722_ok,t156723_ok,t156724_ok,t156725_ok]
  decide +kernel
def t119631 : CertTree := (.conflictDup 0 3 4 7)
theorem t119631_ok : checkTreeNode 11 72 11 [1,4,10,0,6,2,7,0,0,3] [] [] t119631 = true := by
  decide +kernel
def t119630 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t119630_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,7,0,0,3] [10] [] t119630 = true := by
  decide +kernel
def t119629 : CertTree := (.branch false t156719 [(2,t156720),(6,t156721)])
theorem t119629_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,0,10,9,3] [] [] t119629 = true := by
  dsimp only [t119629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156719_ok,t156720_ok,t156721_ok]
  decide +kernel
def t119628 : CertTree := (.conflictDup 5 7 8 10)
theorem t119628_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,10,0,9,3] [] [] t119628 = true := by
  decide +kernel
def t119627 : CertTree := (.conflictDup 0 3 3 6)
theorem t119627_ok : checkTreeNode 11 72 11 [1,4,10,7,6,2,0,0,9,3] [] [] t119627 = true := by
  decide +kernel
def t119626 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t119626_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,0,0,9,3] [10] [] t119626 = true := by
  decide +kernel
def t119625 : CertTree := (.conflictDup 3 5 8 10)
theorem t119625_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,0,9,10,3] [] [] t119625 = true := by
  decide +kernel
def t119624 : CertTree := (.branch false t156716 [(2,t156717),(8,t156718)])
theorem t119624_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,10,9,0,3] [] [] t119624 = true := by
  dsimp only [t119624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156716_ok,t156717_ok,t156718_ok]
  decide +kernel
def t119623 : CertTree := (.conflictDup 0 3 3 6)
theorem t119623_ok : checkTreeNode 11 72 11 [1,4,10,7,6,2,0,9,0,3] [] [] t119623 = true := by
  decide +kernel
def t119622 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t119622_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,0,9,0,3] [10] [] t119622 = true := by
  decide +kernel
def t119621 : CertTree := (.conflictDup 3 5 8 10)
theorem t119621_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,9,0,10,3] [] [] t119621 = true := by
  decide +kernel
def t119620 : CertTree := (.advance 5 7 t156715)
theorem t119620_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,9,10,0,3] [] [] t119620 = true := by
  dsimp only [t119620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156715_ok]
  decide +kernel
def t119619 : CertTree := (.conflictDup 2 4 4 7)
theorem t119619_ok : checkTreeNode 11 72 11 [1,4,10,7,6,2,9,0,0,3] [] [] t119619 = true := by
  decide +kernel
def t119618 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t119618_ok : checkTreeNode 11 72 11 [1,4,0,7,6,2,9,0,0,3] [10] [] t119618 = true := by
  decide +kernel
def t119617 : CertTree := (.advance 1 3 t156714)
theorem t119617_ok : checkTreeNode 11 72 11 [1,4,7,0,6,2,0,9,10,3] [] [] t119617 = true := by
  dsimp only [t119617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156714_ok]
  decide +kernel
def t119616 : CertTree := (.conflictDup 0 3 5 7)
theorem t119616_ok : checkTreeNode 11 72 11 [1,4,7,0,6,2,10,9,0,3] [] [] t119616 = true := by
  decide +kernel
def t119615 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t119615_ok : checkTreeNode 11 72 11 [1,4,7,10,6,2,0,9,0,3] [] [] t119615 = true := by
  decide +kernel
def t119614 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t119614_ok : checkTreeNode 11 72 11 [1,4,7,0,6,2,0,9,0,3] [10] [] t119614 = true := by
  decide +kernel
def t119613 : CertTree := (.advance 5 7 t156713)
theorem t119613_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,9,8,7,3] [] [] t119613 = true := by
  dsimp only [t119613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156713_ok]
  decide +kernel
def t119612 : CertTree := (.advance 5 7 t156712)
theorem t119612_ok : checkTreeNode 11 72 11 [1,4,8,6,0,2,9,0,7,3] [] [] t119612 = true := by
  dsimp only [t119612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156712_ok]
  decide +kernel
def t119611 : CertTree := (.branch false t156709 [(2,t156710),(4,t156711)])
theorem t119611_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,8,7,9,3] [] [] t119611 = true := by
  dsimp only [t119611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156709_ok,t156710_ok,t156711_ok]
  decide +kernel
def t119610 : CertTree := (.advance 8 10 t156708)
theorem t119610_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,10,8,3] [] [] t119610 = true := by
  dsimp only [t119610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156708_ok]
  decide +kernel
def t119609 : CertTree := (.advance 8 10 t156707)
theorem t119609_ok : checkTreeNode 11 72 11 [1,4,0,6,10,2,7,0,8,3] [] [] t119609 = true := by
  dsimp only [t119609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156707_ok]
  decide +kernel
def t119608 : CertTree := (.advance 8 10 t156706)
theorem t119608_ok : checkTreeNode 11 72 11 [1,4,10,6,0,2,7,0,8,3] [] [] t119608 = true := by
  dsimp only [t119608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156706_ok]
  decide +kernel
def t119607 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t119607_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,0,8,3] [10] [] t119607 = true := by
  decide +kernel
def t119606 : CertTree := (.branch false t156703 [(2,t156704),(4,t156705)])
theorem t119606_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,8,10,3] [] [] t119606 = true := by
  dsimp only [t119606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156703_ok,t156704_ok,t156705_ok]
  decide +kernel
def t119605 : CertTree := (.branch false t156700 [(2,t156701),(8,t156702)])
theorem t119605_ok : checkTreeNode 11 72 11 [1,4,0,6,10,2,7,8,0,3] [] [] t119605 = true := by
  dsimp only [t119605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156700_ok,t156701_ok,t156702_ok]
  decide +kernel
def t119604 : CertTree := (.conflictDup 0 3 6 8)
theorem t119604_ok : checkTreeNode 11 72 11 [1,4,10,6,0,2,7,8,0,3] [] [] t119604 = true := by
  decide +kernel
def t119603 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t119603_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,8,0,3] [10] [] t119603 = true := by
  decide +kernel
def t119602 : CertTree := (.branch false t156696 [(2,t156697),(7,t156698),(8,t156699)])
theorem t119602_ok : checkTreeNode 11 72 11 [1,4,0,6,8,2,7,0,0,3] [] [] t119602 = true := by
  dsimp only [t119602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156696_ok,t156697_ok,t156698_ok,t156699_ok]
  decide +kernel
def t119601 : CertTree := (.conflictDup 0 3 8 10)
theorem t119601_ok : checkTreeNode 11 72 11 [1,4,8,6,0,2,7,0,10,3] [] [] t119601 = true := by
  decide +kernel
def t119600 : CertTree := (.conflictDup 0 4 5 8)
theorem t119600_ok : checkTreeNode 11 72 11 [1,4,8,6,0,2,7,10,0,3] [] [] t119600 = true := by
  decide +kernel
def t119599 : CertTree := (.conflictDup 0 4 4 7)
theorem t119599_ok : checkTreeNode 11 72 11 [1,4,8,6,10,2,7,0,0,3] [] [] t119599 = true := by
  decide +kernel
def t119598 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119598_ok : checkTreeNode 11 72 11 [1,4,8,6,0,2,7,0,0,3] [10] [] t119598 = true := by
  decide +kernel
def t119597 : CertTree := (.advance 8 10 t156695)
theorem t119597_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,10,8,3] [] [] t119597 = true := by
  dsimp only [t119597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156695_ok]
  decide +kernel
def t119596 : CertTree := (.advance 8 10 t156694)
theorem t119596_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,10,0,8,3] [] [] t119596 = true := by
  dsimp only [t119596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156694_ok]
  decide +kernel
def t119595 : CertTree := (.conflictDup 0 3 3 6)
theorem t119595_ok : checkTreeNode 11 72 11 [1,4,10,6,7,2,0,0,8,3] [] [] t119595 = true := by
  decide +kernel
def t119594 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t119594_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,0,8,3] [10] [] t119594 = true := by
  decide +kernel
def t119593 : CertTree := (.conflictDup 3 5 8 10)
theorem t119593_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,8,10,3] [] [] t119593 = true := by
  decide +kernel
def t119592 : CertTree := (.branch false t156691 [(2,t156692),(8,t156693)])
theorem t119592_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,10,8,0,3] [] [] t119592 = true := by
  dsimp only [t119592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156691_ok,t156692_ok,t156693_ok]
  decide +kernel
def t119591 : CertTree := (.conflictDup 0 3 3 6)
theorem t119591_ok : checkTreeNode 11 72 11 [1,4,10,6,7,2,0,8,0,3] [] [] t119591 = true := by
  decide +kernel
def t119590 : CertTree := (.dual 10005 [(556,p 0x54a4a0a94730a39439c834618830c2),(555,p 0x2a52503c739839ca1c318818c2),(556,p 0x1529281e39cc1c318818c2)] [])
theorem t119590_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,8,0,3] [10] [] t119590 = true := by
  decide +kernel
def t119589 : CertTree := (.branch false t156687 [(2,t156688),(7,t156689),(8,t156690)])
theorem t119589_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,8,0,0,3] [] [] t119589 = true := by
  dsimp only [t119589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156687_ok,t156688_ok,t156689_ok,t156690_ok]
  decide +kernel
def t81179 : CertTree := (.advance 8 10 t119654)
theorem t81179_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,9,7,3] [] [] t81179 = true := by
  dsimp only [t81179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119654_ok]
  decide +kernel
def t81178 : CertTree := (.advance 8 10 t119653)
theorem t81178_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,9,0,7,3] [] [] t81178 = true := by
  dsimp only [t81178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119653_ok]
  decide +kernel
def t81177 : CertTree := (.advance 8 10 t119652)
theorem t81177_ok : checkTreeNode 11 72 10 [1,4,0,9,6,2,0,0,7,3] [] [] t81177 = true := by
  dsimp only [t81177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119652_ok]
  decide +kernel
def t81176 : CertTree := (.advance 8 10 t119651)
theorem t81176_ok : checkTreeNode 11 72 10 [1,4,9,0,6,2,0,0,7,3] [] [] t81176 = true := by
  dsimp only [t81176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119651_ok]
  decide +kernel
def t81175 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t81175_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,0,7,3] [9] [] t81175 = true := by
  decide +kernel
def t81174 : CertTree := (.branch false t119647 [(2,t119648),(3,t119649),(6,t119650)])
theorem t81174_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,7,9,3] [] [] t81174 = true := by
  dsimp only [t81174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119647_ok,t119648_ok,t119649_ok,t119650_ok]
  decide +kernel
def t81173 : CertTree := (.branch false t119643 [(2,t119644),(3,t119645),(8,t119646)])
theorem t81173_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,9,7,0,3] [] [] t81173 = true := by
  dsimp only [t81173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119643_ok,t119644_ok,t119645_ok,t119646_ok]
  decide +kernel
def t81172 : CertTree := (.branch false t119639 [(2,t119640),(6,t119641),(8,t119642)])
theorem t81172_ok : checkTreeNode 11 72 10 [1,4,0,9,6,2,0,7,0,3] [] [] t81172 = true := by
  dsimp only [t81172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119639_ok,t119640_ok,t119641_ok,t119642_ok]
  decide +kernel
def t81171 : CertTree := (.branch false t119635 [(3,t119636),(6,t119637),(8,t119638)])
theorem t81171_ok : checkTreeNode 11 72 10 [1,4,9,0,6,2,0,7,0,3] [] [] t81171 = true := by
  dsimp only [t81171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119635_ok,t119636_ok,t119637_ok,t119638_ok]
  decide +kernel
def t81170 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t81170_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,7,0,3] [9] [] t81170 = true := by
  decide +kernel
def t81169 : CertTree := (.branch false t119630 [(2,t119631),(3,t119632),(7,t119633),(8,t119634)])
theorem t81169_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,7,0,0,3] [] [] t81169 = true := by
  dsimp only [t81169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119630_ok,t119631_ok,t119632_ok,t119633_ok,t119634_ok]
  decide +kernel
def t81168 : CertTree := (.branch false t119626 [(2,t119627),(6,t119628),(7,t119629)])
theorem t81168_ok : checkTreeNode 11 72 10 [1,4,0,7,6,2,0,0,9,3] [] [] t81168 = true := by
  dsimp only [t81168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119626_ok,t119627_ok,t119628_ok,t119629_ok]
  decide +kernel
def t81167 : CertTree := (.branch false t119622 [(2,t119623),(6,t119624),(8,t119625)])
theorem t81167_ok : checkTreeNode 11 72 10 [1,4,0,7,6,2,0,9,0,3] [] [] t81167 = true := by
  dsimp only [t81167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119622_ok,t119623_ok,t119624_ok,t119625_ok]
  decide +kernel
def t81166 : CertTree := (.branch false t119618 [(2,t119619),(7,t119620),(8,t119621)])
theorem t81166_ok : checkTreeNode 11 72 10 [1,4,0,7,6,2,9,0,0,3] [] [] t81166 = true := by
  dsimp only [t81166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119618_ok,t119619_ok,t119620_ok,t119621_ok]
  decide +kernel
def t81165 : CertTree := (.conflictDup 1 3 3 5)
theorem t81165_ok : checkTreeNode 11 72 10 [1,4,9,7,6,2,0,0,0,3] [] [] t81165 = true := by
  decide +kernel
def t81164 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t81164_ok : checkTreeNode 11 72 10 [1,4,0,7,6,2,0,0,0,3] [9] [] t81164 = true := by
  decide +kernel
def t81163 : CertTree := (.conflictDup 0 3 8 10)
theorem t81163_ok : checkTreeNode 11 72 10 [1,4,7,0,6,2,0,0,9,3] [] [] t81163 = true := by
  decide +kernel
def t81162 : CertTree := (.branch false t119614 [(3,t119615),(6,t119616),(8,t119617)])
theorem t81162_ok : checkTreeNode 11 72 10 [1,4,7,0,6,2,0,9,0,3] [] [] t81162 = true := by
  dsimp only [t81162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119614_ok,t119615_ok,t119616_ok,t119617_ok]
  decide +kernel
def t81161 : CertTree := (.conflictDup 1 3 5 7)
theorem t81161_ok : checkTreeNode 11 72 10 [1,4,7,0,6,2,9,0,0,3] [] [] t81161 = true := by
  decide +kernel
def t81160 : CertTree := (.dual 10000 [(667,p 0x55554839841ca),(666,p 0x5554c739839ca),(1334,p 0xaa239ce)] [])
theorem t81160_ok : checkTreeNode 11 72 10 [1,4,7,9,6,2,0,0,0,3] [] [] t81160 = true := by
  decide +kernel
def t81159 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39478c41862083102),(858,p 0xaaa78e73073943108),(285,p 0x2a4210),(286,p 0x264210)] [])
theorem t81159_ok : checkTreeNode 11 72 10 [1,4,7,0,6,2,0,0,0,3] [9] [] t81159 = true := by
  decide +kernel
def t81158 : CertTree := (.advance 8 10 t119613)
theorem t81158_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,8,7,3] [] [] t81158 = true := by
  dsimp only [t81158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119613_ok]
  decide +kernel
def t81157 : CertTree := (.conflictDup 3 5 7 9)
theorem t81157_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,8,7,3] [] [] t81157 = true := by
  decide +kernel
def t81156 : CertTree := (.conflictDup 2 4 7 9)
theorem t81156_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,8,7,3] [] [] t81156 = true := by
  decide +kernel
def t81155 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81155_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,8,7,3] [9] [] t81155 = true := by
  decide +kernel
def t81154 : CertTree := (.conflictDup 0 4 7 10)
theorem t81154_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,0,9,7,3] [] [] t81154 = true := by
  decide +kernel
def t81153 : CertTree := (.advance 8 10 t119612)
theorem t81153_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,9,0,7,3] [] [] t81153 = true := by
  dsimp only [t81153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119612_ok]
  decide +kernel
def t81152 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t81152_ok : checkTreeNode 11 72 10 [1,4,8,6,9,2,0,0,7,3] [] [] t81152 = true := by
  decide +kernel
def t81151 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t81151_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,0,0,7,3] [9] [] t81151 = true := by
  decide +kernel
def t81150 : CertTree := (.conflictDup 5 7 8 10)
theorem t81150_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,7,8,3] [] [] t81150 = true := by
  decide +kernel
def t81149 : CertTree := (.conflictDup 4 6 8 10)
theorem t81149_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,7,8,3] [] [] t81149 = true := by
  decide +kernel
def t81148 : CertTree := (.conflictDup 2 4 7 9)
theorem t81148_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,7,8,3] [] [] t81148 = true := by
  decide +kernel
def t81147 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81147_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,7,8,3] [9] [] t81147 = true := by
  decide +kernel
def t81146 : CertTree := (.advance 5 7 t119611)
theorem t81146_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,8,7,9,3] [] [] t81146 = true := by
  dsimp only [t81146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119611_ok]
  decide +kernel
def t81145 : CertTree := (.conflictDup 3 5 6 8)
theorem t81145_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,8,7,0,3] [] [] t81145 = true := by
  decide +kernel
def t81144 : CertTree := (.conflictDup 2 4 6 8)
theorem t81144_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,8,7,0,3] [] [] t81144 = true := by
  decide +kernel
def t81143 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81143_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,8,7,0,3] [9] [] t81143 = true := by
  decide +kernel
def t81142 : CertTree := (.conflictDup 3 6 7 9)
theorem t81142_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,0,7,9,3] [] [] t81142 = true := by
  decide +kernel
def t81141 : CertTree := (.conflictDup 3 6 6 8)
theorem t81141_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,9,7,0,3] [] [] t81141 = true := by
  decide +kernel
def t81140 : CertTree := (.conflictDup 0 3 3 5)
theorem t81140_ok : checkTreeNode 11 72 10 [1,4,9,6,8,2,0,7,0,3] [] [] t81140 = true := by
  decide +kernel
def t81139 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81139_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,0,7,0,3] [9] [] t81139 = true := by
  decide +kernel
def t81138 : CertTree := (.conflictDup 1 3 8 10)
theorem t81138_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,0,7,9,3] [] [] t81138 = true := by
  decide +kernel
def t81137 : CertTree := (.conflictDup 1 4 5 8)
theorem t81137_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,9,7,0,3] [] [] t81137 = true := by
  decide +kernel
def t81136 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81136_ok : checkTreeNode 11 72 10 [1,4,8,6,9,2,0,7,0,3] [] [] t81136 = true := by
  decide +kernel
def t81135 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81135_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,0,7,0,3] [9] [] t81135 = true := by
  decide +kernel
def t81134 : CertTree := (.branch false t119607 [(2,t119608),(4,t119609),(7,t119610)])
theorem t81134_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,7,0,8,3] [] [] t81134 = true := by
  dsimp only [t81134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119607_ok,t119608_ok,t119609_ok,t119610_ok]
  decide +kernel
def t81133 : CertTree := (.branch false t119603 [(2,t119604),(4,t119605),(8,t119606)])
theorem t81133_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,7,8,0,3] [] [] t81133 = true := by
  dsimp only [t81133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119603_ok,t119604_ok,t119605_ok,t119606_ok]
  decide +kernel
def t81132 : CertTree := (.advance 4 6 t119602)
theorem t81132_ok : checkTreeNode 11 72 10 [1,4,0,6,8,2,7,0,0,3] [] [] t81132 = true := by
  dsimp only [t81132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119602_ok]
  decide +kernel
def t81131 : CertTree := (.branch false t119598 [(4,t119599),(7,t119600),(8,t119601)])
theorem t81131_ok : checkTreeNode 11 72 10 [1,4,8,6,0,2,7,0,0,3] [] [] t81131 = true := by
  dsimp only [t81131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119598_ok,t119599_ok,t119600_ok,t119601_ok]
  decide +kernel
def t81130 : CertTree := (.branch false t119594 [(2,t119595),(6,t119596),(7,t119597)])
theorem t81130_ok : checkTreeNode 11 72 10 [1,4,0,6,7,2,0,0,8,3] [] [] t81130 = true := by
  dsimp only [t81130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119594_ok,t119595_ok,t119596_ok,t119597_ok]
  decide +kernel
def t81129 : CertTree := (.branch false t119590 [(2,t119591),(6,t119592),(8,t119593)])
theorem t81129_ok : checkTreeNode 11 72 10 [1,4,0,6,7,2,0,8,0,3] [] [] t81129 = true := by
  dsimp only [t81129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119590_ok,t119591_ok,t119592_ok,t119593_ok]
  decide +kernel
def t81128 : CertTree := (.advance 5 7 t119589)
theorem t81128_ok : checkTreeNode 11 72 10 [1,4,0,6,7,2,8,0,0,3] [] [] t81128 = true := by
  dsimp only [t81128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119589_ok]
  decide +kernel
def t81127 : CertTree := (.conflictDup 0 3 8 10)
theorem t81127_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,0,8,9,3] [] [] t81127 = true := by
  decide +kernel
def t81126 : CertTree := (.conflictDup 1 4 6 8)
theorem t81126_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,9,8,0,3] [] [] t81126 = true := by
  decide +kernel
def t81125 : CertTree := (.conflictDup 1 3 4 6)
theorem t81125_ok : checkTreeNode 11 72 10 [1,4,7,6,9,2,0,8,0,3] [] [] t81125 = true := by
  decide +kernel
def t81124 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81124_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,0,8,0,3] [9] [] t81124 = true := by
  decide +kernel
def t81123 : CertTree := (.conflictDup 0 3 8 10)
theorem t81123_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,8,0,9,3] [] [] t81123 = true := by
  decide +kernel
def t81122 : CertTree := (.conflictDup 1 4 6 8)
theorem t81122_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,8,9,0,3] [] [] t81122 = true := by
  decide +kernel
def t81121 : CertTree := (.conflictDup 1 3 4 6)
theorem t81121_ok : checkTreeNode 11 72 10 [1,4,7,6,9,2,8,0,0,3] [] [] t81121 = true := by
  decide +kernel
def t81120 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t81120_ok : checkTreeNode 11 72 10 [1,4,7,6,0,2,8,0,0,3] [9] [] t81120 = true := by
  decide +kernel
def t47411 : CertTree := (.branch false t81175 [(2,t81176),(3,t81177),(6,t81178),(7,t81179)])
theorem t47411_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,0,0,7,3] [] [] t47411 = true := by
  dsimp only [t47411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81175_ok,t81176_ok,t81177_ok,t81178_ok,t81179_ok]
  decide +kernel
def t47410 : CertTree := (.branch false t81170 [(2,t81171),(3,t81172),(6,t81173),(8,t81174)])
theorem t47410_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,0,7,0,3] [] [] t47410 = true := by
  dsimp only [t47410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81170_ok,t81171_ok,t81172_ok,t81173_ok,t81174_ok]
  decide +kernel
def t47409 : CertTree := (.advance 5 7 t81169)
theorem t47409_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,7,0,0,3] [] [] t47409 = true := by
  dsimp only [t47409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81169_ok]
  decide +kernel
def t47408 : CertTree := (.branch false t81164 [(2,t81165),(6,t81166),(7,t81167),(8,t81168)])
theorem t47408_ok : checkTreeNode 11 72 9 [1,4,0,7,6,2,0,0,0,3] [] [] t47408 = true := by
  dsimp only [t47408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81164_ok,t81165_ok,t81166_ok,t81167_ok,t81168_ok]
  decide +kernel
def t47407 : CertTree := (.branch false t81159 [(3,t81160),(6,t81161),(7,t81162),(8,t81163)])
theorem t47407_ok : checkTreeNode 11 72 9 [1,4,7,0,6,2,0,0,0,3] [] [] t47407 = true := by
  dsimp only [t47407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81159_ok,t81160_ok,t81161_ok,t81162_ok,t81163_ok]
  decide +kernel
def t47406 : CertTree := (.branch false t81155 [(2,t81156),(4,t81157),(6,t81158)])
theorem t47406_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,8,7,3] [] [] t47406 = true := by
  dsimp only [t47406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81155_ok,t81156_ok,t81157_ok,t81158_ok]
  decide +kernel
def t47405 : CertTree := (.conflictDup 5 7 8 10)
theorem t47405_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,0,7,3] [] [] t47405 = true := by
  decide +kernel
def t47404 : CertTree := (.conflictDup 4 6 8 10)
theorem t47404_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,0,7,3] [] [] t47404 = true := by
  decide +kernel
def t47403 : CertTree := (.branch false t81151 [(4,t81152),(6,t81153),(7,t81154)])
theorem t47403_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,0,7,3] [] [] t47403 = true := by
  dsimp only [t47403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81151_ok,t81152_ok,t81153_ok,t81154_ok]
  decide +kernel
def t47402 : CertTree := (.dual 10 [(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2)] [])
theorem t47402_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,0,7,3] [8] [] t47402 = true := by
  decide +kernel
def t47401 : CertTree := (.branch false t81147 [(2,t81148),(4,t81149),(6,t81150)])
theorem t47401_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,7,8,3] [] [] t47401 = true := by
  dsimp only [t47401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81147_ok,t81148_ok,t81149_ok,t81150_ok]
  decide +kernel
def t47400 : CertTree := (.branch false t81143 [(2,t81144),(4,t81145),(8,t81146)])
theorem t47400_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,7,0,3] [] [] t47400 = true := by
  dsimp only [t47400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81143_ok,t81144_ok,t81145_ok,t81146_ok]
  decide +kernel
def t47399 : CertTree := (.branch false t81139 [(2,t81140),(6,t81141),(8,t81142)])
theorem t47399_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,7,0,3] [] [] t47399 = true := by
  dsimp only [t47399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81139_ok,t81140_ok,t81141_ok,t81142_ok]
  decide +kernel
def t47398 : CertTree := (.branch false t81135 [(4,t81136),(6,t81137),(8,t81138)])
theorem t47398_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,7,0,3] [] [] t47398 = true := by
  dsimp only [t47398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81135_ok,t81136_ok,t81137_ok,t81138_ok]
  decide +kernel
def t47397 : CertTree := (.dual 10000 [(769,p 0xa94941528e622394834518828c2),(385,p 0xa94941120e61a314824418820c2)] [])
theorem t47397_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,7,0,3] [8] [] t47397 = true := by
  decide +kernel
def t47396 : CertTree := (.advance 5 7 t81134)
theorem t47396_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,0,8,3] [] [] t47396 = true := by
  dsimp only [t47396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81134_ok]
  decide +kernel
def t47395 : CertTree := (.advance 5 7 t81133)
theorem t47395_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,8,0,3] [] [] t47395 = true := by
  dsimp only [t47395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81133_ok]
  decide +kernel
def t47394 : CertTree := (.advance 5 7 t81132)
theorem t47394_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,7,0,0,3] [] [] t47394 = true := by
  dsimp only [t47394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81132_ok]
  decide +kernel
def t47393 : CertTree := (.advance 5 7 t81131)
theorem t47393_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,7,0,0,3] [] [] t47393 = true := by
  dsimp only [t47393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81131_ok]
  decide +kernel
def t47392 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t47392_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,0,0,3] [8] [] t47392 = true := by
  decide +kernel
def t47391 : CertTree := (.advance 4 6 t81130)
theorem t47391_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,0,8,3] [] [] t47391 = true := by
  dsimp only [t47391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81130_ok]
  decide +kernel
def t47390 : CertTree := (.advance 4 6 t81129)
theorem t47390_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,8,0,3] [] [] t47390 = true := by
  dsimp only [t47390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81129_ok]
  decide +kernel
def t47389 : CertTree := (.advance 4 6 t81128)
theorem t47389_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,8,0,0,3] [] [] t47389 = true := by
  dsimp only [t47389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81128_ok]
  decide +kernel
def t47388 : CertTree := (.conflictDup 0 3 3 5)
theorem t47388_ok : checkTreeNode 11 72 9 [1,4,8,6,7,2,0,0,0,3] [] [] t47388 = true := by
  decide +kernel
def t47387 : CertTree := (.dual 10001 [(513,p 0xaaaa94730939441c83c618830c2),(128,p 0xaaa990730839439c834618830c2),(1795,p 0x1544739c18c6),(1154,p 0x264210)] [])
theorem t47387_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,0,0,3] [8] [] t47387 = true := by
  decide +kernel
def t47386 : CertTree := (.conflictDup 1 3 8 10)
theorem t47386_ok : checkTreeNode 11 72 9 [1,4,7,6,0,2,0,0,8,3] [] [] t47386 = true := by
  decide +kernel
def t47385 : CertTree := (.branch false t81124 [(4,t81125),(6,t81126),(8,t81127)])
theorem t47385_ok : checkTreeNode 11 72 9 [1,4,7,6,0,2,0,8,0,3] [] [] t47385 = true := by
  dsimp only [t47385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81124_ok,t81125_ok,t81126_ok,t81127_ok]
  decide +kernel
def t47384 : CertTree := (.branch false t81120 [(4,t81121),(7,t81122),(8,t81123)])
theorem t47384_ok : checkTreeNode 11 72 9 [1,4,7,6,0,2,8,0,0,3] [] [] t47384 = true := by
  dsimp only [t47384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81120_ok,t81121_ok,t81122_ok,t81123_ok]
  decide +kernel
def t47383 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t47383_ok : checkTreeNode 11 72 9 [1,4,7,6,8,2,0,0,0,3] [] [] t47383 = true := by
  decide +kernel
def t47382 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t47382_ok : checkTreeNode 11 72 9 [1,4,7,6,0,2,0,0,0,3] [8] [] t47382 = true := by
  decide +kernel
def t23780 : CertTree := (.advance 4 6 t47411)
theorem t23780_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,0,7,3] [] [] t23780 = true := by
  dsimp only [t23780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47411_ok]
  decide +kernel
def t23779 : CertTree := (.advance 4 6 t47410)
theorem t23779_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,7,0,3] [] [] t23779 = true := by
  dsimp only [t23779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47410_ok]
  decide +kernel
def t23778 : CertTree := (.advance 4 6 t47409)
theorem t23778_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,7,0,0,3] [] [] t23778 = true := by
  dsimp only [t23778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47409_ok]
  decide +kernel
def t23777 : CertTree := (.advance 4 6 t47408)
theorem t23777_ok : checkTreeNode 11 72 8 [1,4,0,7,6,2,0,0,0,3] [] [] t23777 = true := by
  dsimp only [t23777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47408_ok]
  decide +kernel
def t23776 : CertTree := (.advance 4 6 t47407)
theorem t23776_ok : checkTreeNode 11 72 8 [1,4,7,0,6,2,0,0,0,3] [] [] t23776 = true := by
  dsimp only [t23776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47407_ok]
  decide +kernel
def t23775 : CertTree := (.dual 9999 [(256,p 0x1555524e610728f34618830c2),(1539,p 0x155511ce60e728d1c318818c2),(513,p 0xaa678e730d1c318818c2),(256,p 0x2a88e738b1c318818c2)] [])
theorem t23775_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,0,0,3] [7] [] t23775 = true := by
  decide +kernel
def t23774 : CertTree := (.branch false t47402 [(2,t47403),(4,t47404),(6,t47405),(7,t47406)])
theorem t23774_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,0,7,3] [] [] t23774 = true := by
  dsimp only [t23774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47402_ok,t47403_ok,t47404_ok,t47405_ok,t47406_ok]
  decide +kernel
def t23773 : CertTree := (.branch false t47397 [(2,t47398),(4,t47399),(6,t47400),(8,t47401)])
theorem t23773_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,7,0,3] [] [] t23773 = true := by
  dsimp only [t23773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47397_ok,t47398_ok,t47399_ok,t47400_ok,t47401_ok]
  decide +kernel
def t23772 : CertTree := (.branch false t47392 [(2,t47393),(4,t47394),(7,t47395),(8,t47396)])
theorem t23772_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,7,0,0,3] [] [] t23772 = true := by
  dsimp only [t23772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47392_ok,t47393_ok,t47394_ok,t47395_ok,t47396_ok]
  decide +kernel
def t23771 : CertTree := (.branch false t47387 [(2,t47388),(6,t47389),(7,t47390),(8,t47391)])
theorem t23771_ok : checkTreeNode 11 72 8 [1,4,0,6,7,2,0,0,0,3] [] [] t23771 = true := by
  dsimp only [t23771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47387_ok,t47388_ok,t47389_ok,t47390_ok,t47391_ok]
  decide +kernel
def t23770 : CertTree := (.branch false t47382 [(4,t47383),(6,t47384),(7,t47385),(8,t47386)])
theorem t23770_ok : checkTreeNode 11 72 8 [1,4,7,6,0,2,0,0,0,3] [] [] t23770 = true := by
  dsimp only [t23770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47382_ok,t47383_ok,t47384_ok,t47385_ok,t47386_ok]
  decide +kernel
def t23769 : CertTree := (.dual 10001 [(238,p 0x1555528e622394834618830c2),(714,p 0x1555120e61e314824418820c2),(715,p 0x1555120e61a314824318818c2),(476,p 0x5513c7398294a)] [])
theorem t23769_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,0,0,3] [7] [] t23769 = true := by
  decide +kernel
def t9352 : CertTree := (.branch false t23775 [(2,t23776),(3,t23777),(6,t23778),(7,t23779),(8,t23780)])
theorem t9352_ok : checkTreeNode 11 72 7 [1,4,0,0,6,2,0,0,0,3] [] [] t9352 = true := by
  dsimp only [t9352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23775_ok,t23776_ok,t23777_ok,t23778_ok,t23779_ok,t23780_ok]
  decide +kernel
def t9351 : CertTree := (.branch false t23769 [(2,t23770),(4,t23771),(6,t23772),(7,t23773),(8,t23774)])
theorem t9351_ok : checkTreeNode 11 72 7 [1,4,0,6,0,2,0,0,0,3] [] [] t9351 = true := by
  dsimp only [t9351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23769_ok,t23770_ok,t23771_ok,t23772_ok,t23773_ok,t23774_ok]
  decide +kernel
end Pure11L72
