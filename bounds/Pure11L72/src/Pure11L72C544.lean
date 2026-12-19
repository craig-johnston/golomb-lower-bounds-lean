import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230480 : CertTree := (.conflictDup 0 3 6 9)
theorem t230480_ok : checkTreeNode 11 72 19 [2,1,18,10,5,7,4,9,8,6] [] [] t230480 = true := by
  decide +kernel
def t230479 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230479_ok : checkTreeNode 11 72 19 [2,1,0,10,5,7,4,9,8,6] [18] [] t230479 = true := by
  decide +kernel
def t230152 : CertTree := (.branch false t230479 [(2,t230480)])
theorem t230152_ok : checkTreeNode 11 72 18 [2,1,0,10,5,7,4,9,8,6] [] [] t230152 = true := by
  dsimp only [t230152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230479_ok,t230480_ok]
  decide +kernel
def t230151 : CertTree := (.conflictDup 2 4 7 10)
theorem t230151_ok : checkTreeNode 11 72 18 [2,1,17,8,5,7,4,10,9,6] [] [] t230151 = true := by
  decide +kernel
def t230150 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230150_ok : checkTreeNode 11 72 18 [2,1,0,8,5,7,4,10,9,6] [17] [] t230150 = true := by
  decide +kernel
def t229398 : CertTree := (.conflictDup 0 4 7 9)
theorem t229398_ok : checkTreeNode 11 72 17 [2,1,8,12,5,10,4,16,7,6] [] [] t229398 = true := by
  decide +kernel
def t229397 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229397_ok : checkTreeNode 11 72 17 [2,1,8,12,5,10,4,0,7,6] [16] [] t229397 = true := by
  decide +kernel
def t229396 : CertTree := (.conflictDup 3 5 7 10)
theorem t229396_ok : checkTreeNode 11 72 17 [2,1,9,16,5,13,4,7,8,6] [] [] t229396 = true := by
  decide +kernel
def t229395 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229395_ok : checkTreeNode 11 72 17 [2,1,9,0,5,13,4,7,8,6] [16] [] t229395 = true := by
  decide +kernel
def t229394 : CertTree := (.advance 7 9 t230152)
theorem t229394_ok : checkTreeNode 11 72 17 [2,1,0,10,5,7,4,9,8,6] [] [] t229394 = true := by
  dsimp only [t229394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230152_ok]
  decide +kernel
def t229393 : CertTree := (.branch false t230150 [(2,t230151)])
theorem t229393_ok : checkTreeNode 11 72 17 [2,1,0,8,5,7,4,10,9,6] [] [] t229393 = true := by
  dsimp only [t229393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230150_ok,t230151_ok]
  decide +kernel
def t229392 : CertTree := (.conflictDup 1 5 6 9)
theorem t229392_ok : checkTreeNode 11 72 17 [2,1,8,12,5,10,4,16,6,7] [] [] t229392 = true := by
  decide +kernel
def t229391 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229391_ok : checkTreeNode 11 72 17 [2,1,8,12,5,10,4,0,6,7] [16] [] t229391 = true := by
  decide +kernel
def t227491 : CertTree := (.branch false t229397 [(7,t229398)])
theorem t227491_ok : checkTreeNode 11 72 16 [2,1,8,12,5,10,4,0,7,6] [] [] t227491 = true := by
  dsimp only [t227491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229397_ok,t229398_ok]
  decide +kernel
def t227490 : CertTree := (.branch false t229395 [(3,t229396)])
theorem t227490_ok : checkTreeNode 11 72 16 [2,1,9,0,5,13,4,7,8,6] [] [] t227490 = true := by
  dsimp only [t227490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229395_ok,t229396_ok]
  decide +kernel
def t227489 : CertTree := (.advance 4 7 t229394)
theorem t227489_ok : checkTreeNode 11 72 16 [2,1,0,10,5,7,4,9,8,6] [] [] t227489 = true := by
  dsimp only [t227489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229394_ok]
  decide +kernel
def t227488 : CertTree := (.advance 4 7 t229393)
theorem t227488_ok : checkTreeNode 11 72 16 [2,1,0,8,5,7,4,10,9,6] [] [] t227488 = true := by
  dsimp only [t227488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229393_ok]
  decide +kernel
def t227487 : CertTree := (.branch false t229391 [(7,t229392)])
theorem t227487_ok : checkTreeNode 11 72 16 [2,1,8,12,5,10,4,0,6,7] [] [] t227487 = true := by
  dsimp only [t227487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229391_ok,t229392_ok]
  decide +kernel
def t223912 : CertTree := (.advance 4 6 t227491)
theorem t223912_ok : checkTreeNode 11 72 15 [2,1,8,12,5,10,4,0,7,6] [] [] t223912 = true := by
  dsimp only [t223912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227491_ok]
  decide +kernel
def t223911 : CertTree := (.advance 7 9 t227490)
theorem t223911_ok : checkTreeNode 11 72 15 [2,1,9,0,5,13,4,7,8,6] [] [] t223911 = true := by
  dsimp only [t223911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227490_ok]
  decide +kernel
def t223910 : CertTree := (.advance 3 5 t227489)
theorem t223910_ok : checkTreeNode 11 72 15 [2,1,0,10,5,7,4,9,8,6] [] [] t223910 = true := by
  dsimp only [t223910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227489_ok]
  decide +kernel
def t223909 : CertTree := (.advance 8 10 t227488)
theorem t223909_ok : checkTreeNode 11 72 15 [2,1,0,8,5,7,4,10,9,6] [] [] t223909 = true := by
  dsimp only [t223909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227488_ok]
  decide +kernel
def t223908 : CertTree := (.conflictDup 1 5 7 10)
theorem t223908_ok : checkTreeNode 11 72 15 [2,1,7,14,5,11,4,9,12,6] [] [] t223908 = true := by
  decide +kernel
def t223907 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223907_ok : checkTreeNode 11 72 15 [2,1,7,0,5,11,4,9,12,6] [14] [] t223907 = true := by
  decide +kernel
def t223906 : CertTree := (.advance 4 6 t227487)
theorem t223906_ok : checkTreeNode 11 72 15 [2,1,8,12,5,10,4,0,6,7] [] [] t223906 = true := by
  dsimp only [t223906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227487_ok]
  decide +kernel
def t215416 : CertTree := (.advance 5 7 t223912)
theorem t215416_ok : checkTreeNode 11 72 14 [2,1,8,12,5,10,4,0,7,6] [] [] t215416 = true := by
  dsimp only [t215416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223912_ok]
  decide +kernel
def t215415 : CertTree := (.advance 8 10 t223911)
theorem t215415_ok : checkTreeNode 11 72 14 [2,1,9,0,5,13,4,7,8,6] [] [] t215415 = true := by
  dsimp only [t215415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223911_ok]
  decide +kernel
def t215414 : CertTree := (.conflictDup 0 4 6 10)
theorem t215414_ok : checkTreeNode 11 72 14 [2,1,9,13,5,0,4,7,8,6] [] [] t215414 = true := by
  decide +kernel
def t215413 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215413_ok : checkTreeNode 11 72 14 [2,1,9,0,5,0,4,7,8,6] [13] [] t215413 = true := by
  decide +kernel
def t215412 : CertTree := (.advance 8 10 t223910)
theorem t215412_ok : checkTreeNode 11 72 14 [2,1,0,10,5,7,4,9,8,6] [] [] t215412 = true := by
  dsimp only [t215412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223910_ok]
  decide +kernel
def t215411 : CertTree := (.advance 6 8 t223909)
theorem t215411_ok : checkTreeNode 11 72 14 [2,1,0,8,5,7,4,10,9,6] [] [] t215411 = true := by
  dsimp only [t215411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223909_ok]
  decide +kernel
def t215410 : CertTree := (.branch false t223907 [(3,t223908)])
theorem t215410_ok : checkTreeNode 11 72 14 [2,1,7,0,5,11,4,9,12,6] [] [] t215410 = true := by
  dsimp only [t215410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223907_ok,t223908_ok]
  decide +kernel
def t215409 : CertTree := (.advance 5 7 t223906)
theorem t215409_ok : checkTreeNode 11 72 14 [2,1,8,12,5,10,4,0,6,7] [] [] t215409 = true := by
  dsimp only [t215409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223906_ok]
  decide +kernel
def t198049 : CertTree := (.conflictDup 4 6 7 9)
theorem t198049_ok : checkTreeNode 11 72 13 [2,1,8,0,5,12,4,10,7,6] [] [] t198049 = true := by
  decide +kernel
def t198048 : CertTree := (.conflictDup 0 4 7 10)
theorem t198048_ok : checkTreeNode 11 72 13 [2,1,8,12,5,0,4,10,7,6] [] [] t198048 = true := by
  decide +kernel
def t198047 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198047_ok : checkTreeNode 11 72 13 [2,1,8,0,5,0,4,10,7,6] [12] [] t198047 = true := by
  decide +kernel
def t198046 : CertTree := (.conflictDup 4 7 7 9)
theorem t198046_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,4,12,7,6] [] [] t198046 = true := by
  decide +kernel
def t198045 : CertTree := (.advance 8 10 t215416)
theorem t198045_ok : checkTreeNode 11 72 13 [2,1,8,12,5,10,4,0,7,6] [] [] t198045 = true := by
  dsimp only [t198045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215416_ok]
  decide +kernel
def t198044 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198044_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,4,0,7,6] [12] [] t198044 = true := by
  decide +kernel
def t198043 : CertTree := (.branch false t215413 [(3,t215414),(5,t215415)])
theorem t198043_ok : checkTreeNode 11 72 13 [2,1,9,0,5,0,4,7,8,6] [] [] t198043 = true := by
  dsimp only [t198043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215413_ok,t215414_ok,t215415_ok]
  decide +kernel
def t198042 : CertTree := (.advance 6 8 t215412)
theorem t198042_ok : checkTreeNode 11 72 13 [2,1,0,10,5,7,4,9,8,6] [] [] t198042 = true := by
  dsimp only [t198042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215412_ok]
  decide +kernel
def t198041 : CertTree := (.advance 3 5 t215411)
theorem t198041_ok : checkTreeNode 11 72 13 [2,1,0,8,5,7,4,10,9,6] [] [] t198041 = true := by
  dsimp only [t198041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215411_ok]
  decide +kernel
def t198040 : CertTree := (.conflictDup 4 6 8 10)
theorem t198040_ok : checkTreeNode 11 72 13 [2,1,7,0,5,12,4,9,11,6] [] [] t198040 = true := by
  decide +kernel
def t198039 : CertTree := (.conflictDup 3 5 8 10)
theorem t198039_ok : checkTreeNode 11 72 13 [2,1,7,12,5,0,4,9,11,6] [] [] t198039 = true := by
  decide +kernel
def t198038 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198038_ok : checkTreeNode 11 72 13 [2,1,7,0,5,0,4,9,11,6] [12] [] t198038 = true := by
  decide +kernel
def t198037 : CertTree := (.advance 6 8 t215410)
theorem t198037_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,4,9,12,6] [] [] t198037 = true := by
  dsimp only [t198037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215410_ok]
  decide +kernel
def t198036 : CertTree := (.conflictDup 2 5 5 8)
theorem t198036_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,4,9,0,6] [] [] t198036 = true := by
  decide +kernel
def t198035 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198035_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,4,9,0,6] [12] [] t198035 = true := by
  decide +kernel
def t198034 : CertTree := (.conflictDup 5 7 7 9)
theorem t198034_ok : checkTreeNode 11 72 13 [2,1,8,0,5,12,4,10,6,7] [] [] t198034 = true := by
  decide +kernel
def t198033 : CertTree := (.conflictDup 0 4 7 10)
theorem t198033_ok : checkTreeNode 11 72 13 [2,1,8,12,5,0,4,10,6,7] [] [] t198033 = true := by
  decide +kernel
def t198032 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198032_ok : checkTreeNode 11 72 13 [2,1,8,0,5,0,4,10,6,7] [12] [] t198032 = true := by
  decide +kernel
def t198031 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t198031_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,4,12,6,7] [] [] t198031 = true := by
  decide +kernel
def t198030 : CertTree := (.advance 8 10 t215409)
theorem t198030_ok : checkTreeNode 11 72 13 [2,1,8,12,5,10,4,0,6,7] [] [] t198030 = true := by
  dsimp only [t198030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215409_ok]
  decide +kernel
def t198029 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198029_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,4,0,6,7] [12] [] t198029 = true := by
  decide +kernel
def t170161 : CertTree := (.branch false t198047 [(3,t198048),(5,t198049)])
theorem t170161_ok : checkTreeNode 11 72 12 [2,1,8,0,5,0,4,10,7,6] [] [] t170161 = true := by
  dsimp only [t170161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198047_ok,t198048_ok,t198049_ok]
  decide +kernel
def t170160 : CertTree := (.branch false t198044 [(3,t198045),(7,t198046)])
theorem t170160_ok : checkTreeNode 11 72 12 [2,1,8,0,5,10,4,0,7,6] [] [] t170160 = true := by
  dsimp only [t170160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198044_ok,t198045_ok,t198046_ok]
  decide +kernel
def t170159 : CertTree := (.advance 0 3 t198043)
theorem t170159_ok : checkTreeNode 11 72 12 [2,1,9,0,5,0,4,7,8,6] [] [] t170159 = true := by
  dsimp only [t170159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198043_ok]
  decide +kernel
def t170158 : CertTree := (.advance 4 6 t198042)
theorem t170158_ok : checkTreeNode 11 72 12 [2,1,0,10,5,7,4,9,8,6] [] [] t170158 = true := by
  dsimp only [t170158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198042_ok]
  decide +kernel
def t170157 : CertTree := (.advance 4 6 t198041)
theorem t170157_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,4,10,9,6] [] [] t170157 = true := by
  dsimp only [t170157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198041_ok]
  decide +kernel
def t170156 : CertTree := (.conflictDup 6 8 8 10)
theorem t170156_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,11,9,6] [] [] t170156 = true := by
  decide +kernel
def t170155 : CertTree := (.conflictDup 5 7 8 10)
theorem t170155_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,4,0,9,6] [] [] t170155 = true := by
  decide +kernel
def t170154 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t170154_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,4,0,9,6] [] [] t170154 = true := by
  decide +kernel
def t170153 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t170153_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,0,9,6] [11] [] t170153 = true := by
  decide +kernel
def t170152 : CertTree := (.branch false t198038 [(3,t198039),(5,t198040)])
theorem t170152_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,9,11,6] [] [] t170152 = true := by
  dsimp only [t170152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198038_ok,t198039_ok,t198040_ok]
  decide +kernel
def t170151 : CertTree := (.branch false t198035 [(3,t198036),(8,t198037)])
theorem t170151_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,4,9,0,6] [] [] t170151 = true := by
  dsimp only [t170151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198035_ok,t198036_ok,t198037_ok]
  decide +kernel
def t170150 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t170150_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,4,9,0,6] [] [] t170150 = true := by
  decide +kernel
def t170149 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170149_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,9,0,6] [11] [] t170149 = true := by
  decide +kernel
def t170148 : CertTree := (.branch false t198032 [(3,t198033),(5,t198034)])
theorem t170148_ok : checkTreeNode 11 72 12 [2,1,8,0,5,0,4,10,6,7] [] [] t170148 = true := by
  dsimp only [t170148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198032_ok,t198033_ok,t198034_ok]
  decide +kernel
def t170147 : CertTree := (.branch false t198029 [(3,t198030),(7,t198031)])
theorem t170147_ok : checkTreeNode 11 72 12 [2,1,8,0,5,10,4,0,6,7] [] [] t170147 = true := by
  dsimp only [t170147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198029_ok,t198030_ok,t198031_ok]
  decide +kernel
def t170146 : CertTree := (.conflictDup 6 8 8 10)
theorem t170146_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,11,6,9] [] [] t170146 = true := by
  decide +kernel
def t170145 : CertTree := (.conflictDup 5 7 8 10)
theorem t170145_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,4,0,6,9] [] [] t170145 = true := by
  decide +kernel
def t170144 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t170144_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,4,0,6,9] [] [] t170144 = true := by
  decide +kernel
def t170143 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t170143_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,4,0,6,9] [11] [] t170143 = true := by
  decide +kernel
def t133827 : CertTree := (.conflictDup 4 6 7 9)
theorem t133827_ok : checkTreeNode 11 72 11 [2,1,0,9,5,10,4,8,7,6] [] [] t133827 = true := by
  decide +kernel
def t133826 : CertTree := (.conflictDup 0 3 8 10)
theorem t133826_ok : checkTreeNode 11 72 11 [2,1,10,9,5,0,4,8,7,6] [] [] t133826 = true := by
  decide +kernel
def t133825 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133825_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,4,8,7,6] [10] [] t133825 = true := by
  decide +kernel
def t133824 : CertTree := (.advance 0 3 t170161)
theorem t133824_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,4,10,7,6] [] [] t133824 = true := by
  dsimp only [t133824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170161_ok]
  decide +kernel
def t133823 : CertTree := (.advance 0 3 t170160)
theorem t133823_ok : checkTreeNode 11 72 11 [2,1,8,0,5,10,4,0,7,6] [] [] t133823 = true := by
  dsimp only [t133823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170160_ok]
  decide +kernel
def t133822 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t133822_ok : checkTreeNode 11 72 11 [2,1,8,10,5,0,4,0,7,6] [] [] t133822 = true := by
  decide +kernel
def t133821 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133821_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,4,0,7,6] [10] [] t133821 = true := by
  decide +kernel
def t133820 : CertTree := (.advance 6 8 t170159)
theorem t133820_ok : checkTreeNode 11 72 11 [2,1,9,0,5,0,4,7,8,6] [] [] t133820 = true := by
  dsimp only [t133820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170159_ok]
  decide +kernel
def t133819 : CertTree := (.conflictDup 4 6 8 10)
theorem t133819_ok : checkTreeNode 11 72 11 [2,1,0,8,5,10,4,7,9,6] [] [] t133819 = true := by
  decide +kernel
def t133818 : CertTree := (.conflictDup 0 5 6 10)
theorem t133818_ok : checkTreeNode 11 72 11 [2,1,10,8,5,0,4,7,9,6] [] [] t133818 = true := by
  decide +kernel
def t133817 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133817_ok : checkTreeNode 11 72 11 [2,1,0,8,5,0,4,7,9,6] [10] [] t133817 = true := by
  decide +kernel
def t133816 : CertTree := (.advance 5 7 t170158)
theorem t133816_ok : checkTreeNode 11 72 11 [2,1,0,10,5,7,4,9,8,6] [] [] t133816 = true := by
  dsimp only [t133816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170158_ok]
  decide +kernel
def t133815 : CertTree := (.conflictDup 0 3 6 8)
theorem t133815_ok : checkTreeNode 11 72 11 [2,1,10,0,5,7,4,9,8,6] [] [] t133815 = true := by
  decide +kernel
def t133814 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133814_ok : checkTreeNode 11 72 11 [2,1,0,0,5,7,4,9,8,6] [10] [] t133814 = true := by
  decide +kernel
def t133813 : CertTree := (.advance 5 7 t170157)
theorem t133813_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,4,10,9,6] [] [] t133813 = true := by
  dsimp only [t133813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170157_ok]
  decide +kernel
def t133812 : CertTree := (.conflictDup 1 3 5 7)
theorem t133812_ok : checkTreeNode 11 72 11 [2,1,10,8,5,7,4,0,9,6] [] [] t133812 = true := by
  decide +kernel
def t133811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133811_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,4,0,9,6] [10] [] t133811 = true := by
  decide +kernel
def t133810 : CertTree := (.conflictDup 5 7 8 10)
theorem t133810_ok : checkTreeNode 11 72 11 [2,1,0,7,5,10,4,9,8,6] [] [] t133810 = true := by
  decide +kernel
def t133809 : CertTree := (.conflictDup 1 5 7 10)
theorem t133809_ok : checkTreeNode 11 72 11 [2,1,10,7,5,0,4,9,8,6] [] [] t133809 = true := by
  decide +kernel
def t133808 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133808_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,4,9,8,6] [10] [] t133808 = true := by
  decide +kernel
def t133807 : CertTree := (.branch false t170153 [(3,t170154),(5,t170155),(7,t170156)])
theorem t133807_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,4,0,9,6] [] [] t133807 = true := by
  dsimp only [t133807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170153_ok,t170154_ok,t170155_ok,t170156_ok]
  decide +kernel
def t133806 : CertTree := (.branch false t170149 [(3,t170150),(5,t170151),(8,t170152)])
theorem t133806_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,4,9,0,6] [] [] t133806 = true := by
  dsimp only [t133806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170149_ok,t170150_ok,t170151_ok,t170152_ok]
  decide +kernel
def t133805 : CertTree := (.advance 0 3 t170148)
theorem t133805_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,4,10,6,7] [] [] t133805 = true := by
  dsimp only [t133805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170148_ok]
  decide +kernel
def t133804 : CertTree := (.advance 0 3 t170147)
theorem t133804_ok : checkTreeNode 11 72 11 [2,1,8,0,5,10,4,0,6,7] [] [] t133804 = true := by
  dsimp only [t133804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170147_ok]
  decide +kernel
def t133803 : CertTree := (.dual 16 [(1,p 0x2a520e3c73143188),(2,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t133803_ok : checkTreeNode 11 72 11 [2,1,8,10,5,0,4,0,6,7] [] [] t133803 = true := by
  decide +kernel
def t133802 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133802_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,4,0,6,7] [10] [] t133802 = true := by
  decide +kernel
def t133801 : CertTree := (.branch false t170143 [(3,t170144),(5,t170145),(7,t170146)])
theorem t133801_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,4,0,6,9] [] [] t133801 = true := by
  dsimp only [t133801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170143_ok,t170144_ok,t170145_ok,t170146_ok]
  decide +kernel
def t94519 : CertTree := (.conflictDup 5 7 8 10)
theorem t94519_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,8,7,6] [] [] t94519 = true := by
  decide +kernel
def t94518 : CertTree := (.branch false t133825 [(2,t133826),(5,t133827)])
theorem t94518_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,8,7,6] [] [] t94518 = true := by
  dsimp only [t94518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133825_ok,t133826_ok,t133827_ok]
  decide +kernel
def t94517 : CertTree := (.conflictDup 0 3 6 8)
theorem t94517_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,8,7,6] [] [] t94517 = true := by
  decide +kernel
def t94516 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94516_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,8,7,6] [9] [] t94516 = true := by
  decide +kernel
def t94515 : CertTree := (.branch false t133821 [(3,t133822),(5,t133823),(7,t133824)])
theorem t94515_ok : checkTreeNode 11 72 10 [2,1,8,0,5,0,4,0,7,6] [] [] t94515 = true := by
  dsimp only [t94515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133821_ok,t133822_ok,t133823_ok,t133824_ok]
  decide +kernel
def t94514 : CertTree := (.conflictDup 4 6 8 10)
theorem t94514_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,7,8,6] [] [] t94514 = true := by
  decide +kernel
def t94513 : CertTree := (.conflictDup 3 5 8 10)
theorem t94513_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,7,8,6] [] [] t94513 = true := by
  decide +kernel
def t94512 : CertTree := (.advance 1 3 t133820)
theorem t94512_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,7,8,6] [] [] t94512 = true := by
  dsimp only [t94512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133820_ok]
  decide +kernel
def t94511 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94511_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,7,8,6] [9] [] t94511 = true := by
  decide +kernel
def t94510 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94510_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,4,7,9,6] [] [] t94510 = true := by
  decide +kernel
def t94509 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94509_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,4,7,0,6] [] [] t94509 = true := by
  decide +kernel
def t94508 : CertTree := (.conflictDup 0 3 5 7)
theorem t94508_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,4,7,0,6] [] [] t94508 = true := by
  decide +kernel
def t94507 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94507_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,4,7,0,6] [9] [] t94507 = true := by
  decide +kernel
def t94506 : CertTree := (.branch false t133817 [(2,t133818),(5,t133819)])
theorem t94506_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,4,7,9,6] [] [] t94506 = true := by
  dsimp only [t94506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133817_ok,t133818_ok,t133819_ok]
  decide +kernel
def t94505 : CertTree := (.conflictDup 3 5 5 7)
theorem t94505_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,4,7,0,6] [] [] t94505 = true := by
  decide +kernel
def t94504 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t94504_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,4,7,0,6] [] [] t94504 = true := by
  decide +kernel
def t94503 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94503_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,4,7,0,6] [9] [] t94503 = true := by
  decide +kernel
def t94502 : CertTree := (.branch false t133814 [(2,t133815),(3,t133816)])
theorem t94502_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,4,9,8,6] [] [] t94502 = true := by
  dsimp only [t94502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133814_ok,t133815_ok,t133816_ok]
  decide +kernel
def t94501 : CertTree := (.conflictDup 3 5 8 10)
theorem t94501_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,4,0,8,6] [] [] t94501 = true := by
  decide +kernel
def t94500 : CertTree := (.conflictDup 0 3 4 6)
theorem t94500_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,4,0,8,6] [] [] t94500 = true := by
  decide +kernel
def t94499 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94499_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,4,0,8,6] [9] [] t94499 = true := by
  decide +kernel
def t94498 : CertTree := (.branch false t133811 [(2,t133812),(7,t133813)])
theorem t94498_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,4,0,9,6] [] [] t94498 = true := by
  dsimp only [t94498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133811_ok,t133812_ok,t133813_ok]
  decide +kernel
def t94497 : CertTree := (.conflictDup 3 5 6 8)
theorem t94497_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,4,9,0,6] [] [] t94497 = true := by
  decide +kernel
def t94496 : CertTree := (.conflictDup 0 3 4 6)
theorem t94496_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,4,0,0,6] [] [] t94496 = true := by
  decide +kernel
def t94495 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94495_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,4,0,0,6] [9] [] t94495 = true := by
  decide +kernel
def t94494 : CertTree := (.branch false t133808 [(2,t133809),(5,t133810)])
theorem t94494_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,4,9,8,6] [] [] t94494 = true := by
  dsimp only [t94494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133808_ok,t133809_ok,t133810_ok]
  decide +kernel
def t94493 : CertTree := (.conflictDup 4 6 8 10)
theorem t94493_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,4,0,8,6] [] [] t94493 = true := by
  decide +kernel
def t94492 : CertTree := (.conflictDup 0 3 3 5)
theorem t94492_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,4,0,8,6] [] [] t94492 = true := by
  decide +kernel
def t94491 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94491_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,4,0,8,6] [9] [] t94491 = true := by
  decide +kernel
def t94490 : CertTree := (.advance 0 3 t133807)
theorem t94490_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,0,9,6] [] [] t94490 = true := by
  dsimp only [t94490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133807_ok]
  decide +kernel
def t94489 : CertTree := (.advance 0 3 t133806)
theorem t94489_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,9,0,6] [] [] t94489 = true := by
  dsimp only [t94489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133806_ok]
  decide +kernel
def t94488 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t94488_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,4,0,0,6] [] [] t94488 = true := by
  decide +kernel
def t94487 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t94487_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,4,0,0,6] [] [] t94487 = true := by
  decide +kernel
def t94486 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t94486_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,0,0,6] [9] [] t94486 = true := by
  decide +kernel
def t94485 : CertTree := (.conflictDup 5 7 8 10)
theorem t94485_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,8,6,7] [] [] t94485 = true := by
  decide +kernel
def t94484 : CertTree := (.conflictDup 3 5 7 9)
theorem t94484_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,8,6,7] [] [] t94484 = true := by
  decide +kernel
def t94483 : CertTree := (.conflictDup 0 3 6 8)
theorem t94483_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,8,6,7] [] [] t94483 = true := by
  decide +kernel
def t94482 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94482_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,8,6,7] [9] [] t94482 = true := by
  decide +kernel
def t94481 : CertTree := (.branch false t133802 [(3,t133803),(5,t133804),(7,t133805)])
theorem t94481_ok : checkTreeNode 11 72 10 [2,1,8,0,5,0,4,0,6,7] [] [] t94481 = true := by
  dsimp only [t94481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133802_ok,t133803_ok,t133804_ok,t133805_ok]
  decide +kernel
def t94480 : CertTree := (.conflictDup 4 6 8 10)
theorem t94480_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,7,6,8] [] [] t94480 = true := by
  decide +kernel
def t94479 : CertTree := (.conflictDup 3 5 8 10)
theorem t94479_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,7,6,8] [] [] t94479 = true := by
  decide +kernel
def t94478 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t94478_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,7,6,8] [] [] t94478 = true := by
  decide +kernel
def t94477 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94477_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,7,6,8] [9] [] t94477 = true := by
  decide +kernel
def t94476 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94476_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,4,9,6,8] [] [] t94476 = true := by
  decide +kernel
def t94475 : CertTree := (.conflictDup 3 5 8 10)
theorem t94475_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,4,0,6,8] [] [] t94475 = true := by
  decide +kernel
def t94474 : CertTree := (.conflictDup 0 3 4 6)
theorem t94474_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,4,0,6,8] [] [] t94474 = true := by
  decide +kernel
def t94473 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94473_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,4,0,6,8] [9] [] t94473 = true := by
  decide +kernel
def t94472 : CertTree := (.advance 0 3 t133801)
theorem t94472_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,0,6,9] [] [] t94472 = true := by
  dsimp only [t94472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133801_ok]
  decide +kernel
def t94471 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831468a41852082902),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t94471_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,9,6,0] [] [] t94471 = true := by
  decide +kernel
def t94470 : CertTree := (.dual 16 [(1,p 0xa94a495290712830941478c41862082902),(2,p 0x2a52924c841c2908),(8,p 0x5294)] [])
theorem t94470_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,4,0,6,0] [] [] t94470 = true := by
  decide +kernel
def t94469 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t94469_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,4,0,6,0] [] [] t94469 = true := by
  decide +kernel
def t94468 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t94468_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,4,0,6,0] [9] [] t94468 = true := by
  decide +kernel
def t94467 : CertTree := (.conflictDup 4 6 7 9)
theorem t94467_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,6,8,7] [] [] t94467 = true := by
  decide +kernel
def t94466 : CertTree := (.conflictDup 3 5 7 9)
theorem t94466_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,6,8,7] [] [] t94466 = true := by
  decide +kernel
def t94465 : CertTree := (.conflictDup 1 3 6 8)
theorem t94465_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,6,8,7] [] [] t94465 = true := by
  decide +kernel
def t94464 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94464_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,6,8,7] [9] [] t94464 = true := by
  decide +kernel
def t94463 : CertTree := (.conflictDup 5 7 7 9)
theorem t94463_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,4,6,7,8] [] [] t94463 = true := by
  decide +kernel
def t94462 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t94462_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,4,6,7,8] [] [] t94462 = true := by
  decide +kernel
def t94461 : CertTree := (.conflictDup 1 3 6 8)
theorem t94461_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,4,6,7,8] [] [] t94461 = true := by
  decide +kernel
def t94460 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94460_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,4,6,7,8] [9] [] t94460 = true := by
  decide +kernel
def t57468 : CertTree := (.branch false t94516 [(2,t94517),(3,t94518),(5,t94519)])
theorem t57468_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,8,7,6] [] [] t57468 = true := by
  dsimp only [t57468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94516_ok,t94517_ok,t94518_ok,t94519_ok]
  decide +kernel
def t57467 : CertTree := (.conflictDup 4 6 8 10)
theorem t57467_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,0,7,6] [] [] t57467 = true := by
  decide +kernel
def t57466 : CertTree := (.conflictDup 3 5 8 10)
theorem t57466_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,0,7,6] [] [] t57466 = true := by
  decide +kernel
def t57465 : CertTree := (.advance 1 3 t94515)
theorem t57465_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,0,7,6] [] [] t57465 = true := by
  dsimp only [t57465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94515_ok]
  decide +kernel
def t57464 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57464_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,0,7,6] [8] [] t57464 = true := by
  decide +kernel
def t57463 : CertTree := (.branch false t94511 [(2,t94512),(3,t94513),(5,t94514)])
theorem t57463_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,7,8,6] [] [] t57463 = true := by
  dsimp only [t57463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94511_ok,t94512_ok,t94513_ok,t94514_ok]
  decide +kernel
def t57462 : CertTree := (.branch false t94507 [(2,t94508),(3,t94509),(8,t94510)])
theorem t57462_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,7,0,6] [] [] t57462 = true := by
  dsimp only [t57462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94507_ok,t94508_ok,t94509_ok,t94510_ok]
  decide +kernel
def t57461 : CertTree := (.branch false t94503 [(2,t94504),(5,t94505),(8,t94506)])
theorem t57461_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,7,0,6] [] [] t57461 = true := by
  dsimp only [t57461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94503_ok,t94504_ok,t94505_ok,t94506_ok]
  decide +kernel
def t57460 : CertTree := (.conflictDup 0 3 6 8)
theorem t57460_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,7,0,6] [] [] t57460 = true := by
  decide +kernel
def t57459 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57459_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,7,0,6] [8] [] t57459 = true := by
  decide +kernel
def t57458 : CertTree := (.branch false t94499 [(2,t94500),(3,t94501),(7,t94502)])
theorem t57458_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,0,8,6] [] [] t57458 = true := by
  dsimp only [t57458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94499_ok,t94500_ok,t94501_ok,t94502_ok]
  decide +kernel
def t57457 : CertTree := (.conflictDup 4 6 6 8)
theorem t57457_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,8,0,6] [] [] t57457 = true := by
  decide +kernel
def t57456 : CertTree := (.branch false t94495 [(2,t94496),(7,t94497),(8,t94498)])
theorem t57456_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,4,0,0,6] [] [] t57456 = true := by
  dsimp only [t57456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94495_ok,t94496_ok,t94497_ok,t94498_ok]
  decide +kernel
def t57455 : CertTree := (.conflictDup 0 3 5 7)
theorem t57455_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,4,0,0,6] [] [] t57455 = true := by
  decide +kernel
def t57454 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57454_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,0,0,6] [8] [] t57454 = true := by
  decide +kernel
def t57453 : CertTree := (.branch false t94491 [(2,t94492),(5,t94493),(7,t94494)])
theorem t57453_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,4,0,8,6] [] [] t57453 = true := by
  dsimp only [t57453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94491_ok,t94492_ok,t94493_ok,t94494_ok]
  decide +kernel
def t57452 : CertTree := (.conflictDup 3 5 6 8)
theorem t57452_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,4,8,0,6] [] [] t57452 = true := by
  decide +kernel
def t57451 : CertTree := (.conflictDup 3 5 5 7)
theorem t57451_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,4,0,0,6] [] [] t57451 = true := by
  decide +kernel
def t57450 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t57450_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,4,0,0,6] [] [] t57450 = true := by
  decide +kernel
def t57449 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t57449_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,4,0,0,6] [8] [] t57449 = true := by
  decide +kernel
def t57448 : CertTree := (.branch false t94486 [(3,t94487),(5,t94488),(7,t94489),(8,t94490)])
theorem t57448_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,4,0,0,6] [] [] t57448 = true := by
  dsimp only [t57448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94486_ok,t94487_ok,t94488_ok,t94489_ok,t94490_ok]
  decide +kernel
def t57447 : CertTree := (.branch false t94482 [(2,t94483),(3,t94484),(5,t94485)])
theorem t57447_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,8,6,7] [] [] t57447 = true := by
  dsimp only [t57447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94482_ok,t94483_ok,t94484_ok,t94485_ok]
  decide +kernel
def t57446 : CertTree := (.conflictDup 4 6 8 10)
theorem t57446_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,0,6,7] [] [] t57446 = true := by
  decide +kernel
def t57445 : CertTree := (.conflictDup 3 5 8 10)
theorem t57445_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,0,6,7] [] [] t57445 = true := by
  decide +kernel
def t57444 : CertTree := (.advance 1 3 t94481)
theorem t57444_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,0,6,7] [] [] t57444 = true := by
  dsimp only [t57444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94481_ok]
  decide +kernel
def t57443 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57443_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,0,6,7] [8] [] t57443 = true := by
  decide +kernel
def t57442 : CertTree := (.branch false t94477 [(2,t94478),(3,t94479),(5,t94480)])
theorem t57442_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,7,6,8] [] [] t57442 = true := by
  dsimp only [t57442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94477_ok,t94478_ok,t94479_ok,t94480_ok]
  decide +kernel
def t57441 : CertTree := (.conflictDup 4 6 7 9)
theorem t57441_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,7,6,0] [] [] t57441 = true := by
  decide +kernel
def t57440 : CertTree := (.conflictDup 3 5 7 9)
theorem t57440_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,7,6,0] [] [] t57440 = true := by
  decide +kernel
def t57439 : CertTree := (.conflictDup 0 3 6 8)
theorem t57439_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,7,6,0] [] [] t57439 = true := by
  decide +kernel
def t57438 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57438_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,7,6,0] [8] [] t57438 = true := by
  decide +kernel
def t57437 : CertTree := (.branch false t94473 [(2,t94474),(3,t94475),(7,t94476)])
theorem t57437_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,0,6,8] [] [] t57437 = true := by
  dsimp only [t57437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94473_ok,t94474_ok,t94475_ok,t94476_ok]
  decide +kernel
def t57436 : CertTree := (.conflictDup 4 6 6 8)
theorem t57436_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,8,6,0] [] [] t57436 = true := by
  decide +kernel
def t57435 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57435_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,4,0,6,0] [] [] t57435 = true := by
  decide +kernel
def t57434 : CertTree := (.conflictDup 0 3 5 7)
theorem t57434_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,4,0,6,0] [] [] t57434 = true := by
  decide +kernel
def t57433 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57433_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,4,0,6,0] [8] [] t57433 = true := by
  decide +kernel
def t57432 : CertTree := (.branch false t94468 [(3,t94469),(5,t94470),(7,t94471),(9,t94472)])
theorem t57432_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,4,0,6,0] [] [] t57432 = true := by
  dsimp only [t57432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94468_ok,t94469_ok,t94470_ok,t94471_ok,t94472_ok]
  decide +kernel
def t57431 : CertTree := (.branch false t94464 [(2,t94465),(3,t94466),(5,t94467)])
theorem t57431_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,6,8,7] [] [] t57431 = true := by
  dsimp only [t57431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94464_ok,t94465_ok,t94466_ok,t94467_ok]
  decide +kernel
def t57430 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t57430_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,6,0,7] [] [] t57430 = true := by
  decide +kernel
def t57429 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t57429_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,6,0,7] [] [] t57429 = true := by
  decide +kernel
def t57428 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44831458a41852082902),(2,p 0x94a4318c)] [])
theorem t57428_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,6,0,7] [] [] t57428 = true := by
  decide +kernel
def t57427 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57427_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,6,0,7] [8] [] t57427 = true := by
  decide +kernel
def t57426 : CertTree := (.branch false t94460 [(2,t94461),(3,t94462),(5,t94463)])
theorem t57426_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,6,7,8] [] [] t57426 = true := by
  dsimp only [t57426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94460_ok,t94461_ok,t94462_ok,t94463_ok]
  decide +kernel
def t57425 : CertTree := (.conflictDup 4 6 7 9)
theorem t57425_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,4,6,7,0] [] [] t57425 = true := by
  decide +kernel
def t57424 : CertTree := (.conflictDup 3 5 7 9)
theorem t57424_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,4,6,7,0] [] [] t57424 = true := by
  decide +kernel
def t57423 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57423_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,4,6,7,0] [] [] t57423 = true := by
  decide +kernel
def t57422 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57422_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,4,6,7,0] [8] [] t57422 = true := by
  decide +kernel
def t57421 : CertTree := (.conflictDup 4 7 8 10)
theorem t57421_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,4,0,8,7] [] [] t57421 = true := by
  decide +kernel
def t57420 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t57420_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,4,8,0,7] [] [] t57420 = true := by
  decide +kernel
def t57419 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t57419_ok : checkTreeNode 11 72 9 [2,1,0,8,5,6,4,0,0,7] [] [] t57419 = true := by
  decide +kernel
def t57418 : CertTree := (.conflictDup 0 3 4 6)
theorem t57418_ok : checkTreeNode 11 72 9 [2,1,8,0,5,6,4,0,0,7] [] [] t57418 = true := by
  decide +kernel
def t57417 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57417_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,4,0,0,7] [8] [] t57417 = true := by
  decide +kernel
def t29483 : CertTree := (.branch false t57464 [(2,t57465),(3,t57466),(5,t57467),(7,t57468)])
theorem t29483_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,0,7,6] [] [] t29483 = true := by
  dsimp only [t29483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57464_ok,t57465_ok,t57466_ok,t57467_ok,t57468_ok]
  decide +kernel
def t29482 : CertTree := (.branch false t57459 [(2,t57460),(3,t57461),(5,t57462),(8,t57463)])
theorem t29482_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,7,0,6] [] [] t29482 = true := by
  dsimp only [t29482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57459_ok,t57460_ok,t57461_ok,t57462_ok,t57463_ok]
  decide +kernel
def t29481 : CertTree := (.branch false t57454 [(2,t57455),(3,t57456),(7,t57457),(8,t57458)])
theorem t29481_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,4,0,0,6] [] [] t29481 = true := by
  dsimp only [t29481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57454_ok,t57455_ok,t57456_ok,t57457_ok,t57458_ok]
  decide +kernel
def t29480 : CertTree := (.branch false t57449 [(2,t57450),(5,t57451),(7,t57452),(8,t57453)])
theorem t29480_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,4,0,0,6] [] [] t29480 = true := by
  dsimp only [t29480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57449_ok,t57450_ok,t57451_ok,t57452_ok,t57453_ok]
  decide +kernel
def t29479 : CertTree := (.advance 1 3 t57448)
theorem t29479_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,4,0,0,6] [] [] t29479 = true := by
  dsimp only [t29479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57448_ok]
  decide +kernel
def t29478 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t29478_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,0,0,6] [7] [] t29478 = true := by
  decide +kernel
def t29477 : CertTree := (.branch false t57443 [(2,t57444),(3,t57445),(5,t57446),(7,t57447)])
theorem t29477_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,0,6,7] [] [] t29477 = true := by
  dsimp only [t29477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57443_ok,t57444_ok,t57445_ok,t57446_ok,t57447_ok]
  decide +kernel
def t29476 : CertTree := (.branch false t57438 [(2,t57439),(3,t57440),(5,t57441),(9,t57442)])
theorem t29476_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,7,6,0] [] [] t29476 = true := by
  dsimp only [t29476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57438_ok,t57439_ok,t57440_ok,t57441_ok,t57442_ok]
  decide +kernel
def t29475 : CertTree := (.branch false t57433 [(2,t57434),(3,t57435),(7,t57436),(9,t57437)])
theorem t29475_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,4,0,6,0] [] [] t29475 = true := by
  dsimp only [t29475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57433_ok,t57434_ok,t57435_ok,t57436_ok,t57437_ok]
  decide +kernel
def t29474 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t29474_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,4,0,6,0] [] [] t29474 = true := by
  decide +kernel
def t29473 : CertTree := (.advance 1 3 t57432)
theorem t29473_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,4,0,6,0] [] [] t29473 = true := by
  dsimp only [t29473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57432_ok]
  decide +kernel
def t29472 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29472_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,0,6,0] [7] [] t29472 = true := by
  decide +kernel
def t29471 : CertTree := (.branch false t57427 [(2,t57428),(3,t57429),(5,t57430),(8,t57431)])
theorem t29471_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,6,0,7] [] [] t29471 = true := by
  dsimp only [t29471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57427_ok,t57428_ok,t57429_ok,t57430_ok,t57431_ok]
  decide +kernel
def t29470 : CertTree := (.branch false t57422 [(2,t57423),(3,t57424),(5,t57425),(9,t57426)])
theorem t29470_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,6,7,0] [] [] t29470 = true := by
  dsimp only [t29470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57422_ok,t57423_ok,t57424_ok,t57425_ok,t57426_ok]
  decide +kernel
def t29469 : CertTree := (.dual 9999 [(256,p 0x1554a4a0524e252612928f2c518820c2),(1026,p 0x555292814938d2c418820c2),(256,p 0x555292814938b1c318818c2),(257,p 0x2a4a52),(3590,p 0x5294)] [])
theorem t29469_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,4,6,0,0] [] [] t29469 = true := by
  decide +kernel
def t29468 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29468_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,4,6,0,0] [] [] t29468 = true := by
  decide +kernel
def t29467 : CertTree := (.conflictDup 0 3 6 8)
theorem t29467_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,4,6,0,0] [] [] t29467 = true := by
  decide +kernel
def t29466 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29466_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,4,6,0,0] [7] [] t29466 = true := by
  decide +kernel
def t29465 : CertTree := (.branch false t57417 [(2,t57418),(3,t57419),(7,t57420),(8,t57421)])
theorem t29465_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,4,0,0,7] [] [] t29465 = true := by
  dsimp only [t29465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57417_ok,t57418_ok,t57419_ok,t57420_ok,t57421_ok]
  decide +kernel
def t29464 : CertTree := (.dual 10000 [(312,p 0x1529492a520e29061482913c718830c2),(313,p 0x1529492a520e250612828f2c518828c2),(938,p 0x54a524990838b1c318818c2)] [])
theorem t29464_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,4,0,7,0] [] [] t29464 = true := by
  decide +kernel
def t29463 : CertTree := (.conflictDup 4 6 6 8)
theorem t29463_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,4,7,0,0] [] [] t29463 = true := by
  decide +kernel
def t29462 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29462_ok : checkTreeNode 11 72 8 [2,1,0,7,5,6,4,0,0,0] [] [] t29462 = true := by
  decide +kernel
def t29461 : CertTree := (.conflictDup 0 3 5 7)
theorem t29461_ok : checkTreeNode 11 72 8 [2,1,7,0,5,6,4,0,0,0] [] [] t29461 = true := by
  decide +kernel
def t29460 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29460_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,4,0,0,0] [7] [] t29460 = true := by
  decide +kernel
def t12227 : CertTree := (.branch false t29478 [(2,t29479),(3,t29480),(5,t29481),(7,t29482),(8,t29483)])
theorem t12227_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,4,0,0,6] [] [] t12227 = true := by
  dsimp only [t12227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29478_ok,t29479_ok,t29480_ok,t29481_ok,t29482_ok,t29483_ok]
  decide +kernel
def t12226 : CertTree := (.branch false t29472 [(2,t29473),(3,t29474),(5,t29475),(7,t29476),(9,t29477)])
theorem t12226_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,4,0,6,0] [] [] t12226 = true := by
  dsimp only [t12226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29472_ok,t29473_ok,t29474_ok,t29475_ok,t29476_ok,t29477_ok]
  decide +kernel
def t12225 : CertTree := (.branch false t29466 [(2,t29467),(3,t29468),(5,t29469),(8,t29470),(9,t29471)])
theorem t12225_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,4,6,0,0] [] [] t12225 = true := by
  dsimp only [t12225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29466_ok,t29467_ok,t29468_ok,t29469_ok,t29470_ok,t29471_ok]
  decide +kernel
def t12224 : CertTree := (.branch false t29460 [(2,t29461),(3,t29462),(7,t29463),(8,t29464),(9,t29465)])
theorem t12224_ok : checkTreeNode 11 72 7 [2,1,0,0,5,6,4,0,0,0] [] [] t12224 = true := by
  dsimp only [t12224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29460_ok,t29461_ok,t29462_ok,t29463_ok,t29464_ok,t29465_ok]
  decide +kernel
def t12223 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12223_ok : checkTreeNode 11 72 7 [2,1,0,6,5,0,4,0,0,0] [] [] t12223 = true := by
  decide +kernel
def t12222 : CertTree := (.dual 1 [(1,p 0x2a99084063182108)] [])
theorem t12222_ok : checkTreeNode 11 72 7 [2,1,6,0,5,0,4,0,0,0] [] [] t12222 = true := by
  decide +kernel
def t12221 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12221_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,4,0,0,0] [6] [] t12221 = true := by
  decide +kernel
def t3829 : CertTree := (.branch false t12221 [(2,t12222),(3,t12223),(5,t12224),(7,t12225),(8,t12226),(9,t12227)])
theorem t3829_ok : checkTreeNode 11 72 6 [2,1,0,0,5,0,4,0,0,0] [] [] t3829 = true := by
  dsimp only [t3829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12221_ok,t12222_ok,t12223_ok,t12224_ok,t12225_ok,t12226_ok,t12227_ok]
  decide +kernel
end Pure11L72
