import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t25413 : CertTree := (.conflictDup 6 8 8 10)
theorem t25413_ok : checkTreeNode 12 85 9 [1,0,3,0,2,0,7,6,8,5,4] [] [] t25413 = true := by
  decide +kernel
def t25412 : CertTree := (.dual 10004 [(366,p 0x5cb4a05a4e292614928f1c831a3082),(122,p 0x172d2812938d1883162882),(610,p 0xb96940d18830e1882),(731,p 0x25290e1882)] [])
theorem t25412_ok : checkTreeNode 12 85 9 [1,0,3,0,2,8,7,6,0,5,4] [] [] t25412 = true := by
  decide +kernel
def t25411 : CertTree := (.conflictDup 2 5 6 8)
theorem t25411_ok : checkTreeNode 12 85 9 [1,0,3,8,2,0,7,6,0,5,4] [] [] t25411 = true := by
  decide +kernel
def t25410 : CertTree := (.conflictDup 0 2 9 11)
theorem t25410_ok : checkTreeNode 12 85 9 [1,8,3,0,2,0,7,6,0,5,4] [] [] t25410 = true := by
  decide +kernel
def t25409 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25409_ok : checkTreeNode 12 85 9 [1,0,3,0,2,0,7,6,0,5,4] [8] [] t25409 = true := by
  decide +kernel
def t25408 : CertTree := (.conflictDup 6 8 8 10)
theorem t25408_ok : checkTreeNode 12 85 9 [1,0,3,0,2,0,6,7,8,5,4] [] [] t25408 = true := by
  decide +kernel
def t25407 : CertTree := (.dual 10004 [(366,p 0x5cb4a05a4e292614928f1c831a3082),(122,p 0x172d2812938d1883162882),(610,p 0xb96940d18830e1882),(731,p 0x25290e1882)] [])
theorem t25407_ok : checkTreeNode 12 85 9 [1,0,3,0,2,8,6,7,0,5,4] [] [] t25407 = true := by
  decide +kernel
def t25406 : CertTree := (.conflictDup 2 5 6 8)
theorem t25406_ok : checkTreeNode 12 85 9 [1,0,3,8,2,0,6,7,0,5,4] [] [] t25406 = true := by
  decide +kernel
def t25405 : CertTree := (.conflictDup 0 2 9 11)
theorem t25405_ok : checkTreeNode 12 85 9 [1,8,3,0,2,0,6,7,0,5,4] [] [] t25405 = true := by
  decide +kernel
def t25404 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25404_ok : checkTreeNode 12 85 9 [1,0,3,0,2,0,6,7,0,5,4] [8] [] t25404 = true := by
  decide +kernel
def t25403 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t25403_ok : checkTreeNode 12 85 9 [1,0,3,0,2,5,0,0,8,6,4] [] [] t25403 = true := by
  decide +kernel
def t25402 : CertTree := (.dual 10004 [(366,p 0xb96941728e614728f1c831a3082),(122,p 0xb96941320e610728d1883162882),(610,p 0xb96941120e610728d18830e1882),(731,p 0x25290e1882)] [])
theorem t25402_ok : checkTreeNode 12 85 9 [1,0,3,0,2,5,0,8,0,6,4] [] [] t25402 = true := by
  decide +kernel
def t25401 : CertTree := (.dual 10006 [(179,p 0xbae5a0e2d0614829120831e3882),(357,p 0xbae5a0e290610828f1c83162882),(178,p 0x5d1210710830910830e1882),(893,p 0x2e890838910830e1882),(179,p 0x2a890838910830e1882)] [])
theorem t25401_ok : checkTreeNode 12 85 9 [1,0,3,0,2,5,8,0,0,6,4] [] [] t25401 = true := by
  decide +kernel
def t25400 : CertTree := (.conflictDup 3 5 9 11)
theorem t25400_ok : checkTreeNode 12 85 9 [1,0,3,8,2,5,0,0,0,6,4] [] [] t25400 = true := by
  decide +kernel
def t25399 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t25399_ok : checkTreeNode 12 85 9 [1,8,3,0,2,5,0,0,0,6,4] [] [] t25399 = true := by
  decide +kernel
def t25398 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t25398_ok : checkTreeNode 12 85 9 [1,0,3,0,2,5,0,0,0,6,4] [8] [] t25398 = true := by
  decide +kernel
def t12428 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t12428_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,0,6,7,5,4] [] [] t12428 = true := by
  decide +kernel
def t12427 : CertTree := (.branch false t25409 [(1,t25410),(3,t25411),(5,t25412),(8,t25413)])
theorem t12427_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,7,6,0,5,4] [] [] t12427 = true := by
  dsimp only [t12427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25409_ok,t25410_ok,t25411_ok,t25412_ok,t25413_ok]
  decide +kernel
def t12426 : CertTree := (.conflictDup 4 6 9 11)
theorem t12426_ok : checkTreeNode 12 85 8 [1,0,3,0,2,7,0,6,0,5,4] [] [] t12426 = true := by
  decide +kernel
def t12425 : CertTree := (.conflictDup 3 5 9 11)
theorem t12425_ok : checkTreeNode 12 85 8 [1,0,3,7,2,0,0,6,0,5,4] [] [] t12425 = true := by
  decide +kernel
def t12424 : CertTree := (.dual 9 [(1,p 0xb96941344831468a41852082902),(2,p 0x25291e318c)] [])
theorem t12424_ok : checkTreeNode 12 85 8 [1,7,3,0,2,0,0,6,0,5,4] [] [] t12424 = true := by
  decide +kernel
def t12423 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12423_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,0,6,0,5,4] [7] [] t12423 = true := by
  decide +kernel
def t12422 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12422_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,0,7,5,4] [] [] t12422 = true := by
  decide +kernel
def t12421 : CertTree := (.branch false t25404 [(1,t25405),(3,t25406),(5,t25407),(8,t25408)])
theorem t12421_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,7,0,5,4] [] [] t12421 = true := by
  dsimp only [t12421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25404_ok,t25405_ok,t25406_ok,t25407_ok,t25408_ok]
  decide +kernel
def t12420 : CertTree := (.conflictDup 4 6 9 11)
theorem t12420_ok : checkTreeNode 12 85 8 [1,0,3,0,2,7,6,0,0,5,4] [] [] t12420 = true := by
  decide +kernel
def t12419 : CertTree := (.conflictDup 3 5 9 11)
theorem t12419_ok : checkTreeNode 12 85 8 [1,0,3,7,2,0,6,0,0,5,4] [] [] t12419 = true := by
  decide +kernel
def t12418 : CertTree := (.dual 4 [(1,p 0x2e990838f1cc5162906),(1,p 0x4210)] [])
theorem t12418_ok : checkTreeNode 12 85 8 [1,7,3,0,2,0,6,0,0,5,4] [] [] t12418 = true := by
  decide +kernel
def t12417 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12417_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,0,0,5,4] [7] [] t12417 = true := by
  decide +kernel
def t12416 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t12416_ok : checkTreeNode 12 85 8 [1,0,3,0,2,6,0,0,7,5,4] [] [] t12416 = true := by
  decide +kernel
def t12415 : CertTree := (.dual 40 [(1,p 0xb96941320e610728d1883162882),(5,p 0xb96941120e610728d18830e1882),(3,p 0x4a521ce70e1882)] [])
theorem t12415_ok : checkTreeNode 12 85 8 [1,0,3,0,2,6,0,7,0,5,4] [] [] t12415 = true := by
  decide +kernel
def t12414 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12414_ok : checkTreeNode 12 85 8 [1,0,3,0,2,6,7,0,0,5,4] [] [] t12414 = true := by
  decide +kernel
def t12413 : CertTree := (.conflictDup 3 5 9 11)
theorem t12413_ok : checkTreeNode 12 85 8 [1,0,3,7,2,6,0,0,0,5,4] [] [] t12413 = true := by
  decide +kernel
def t12412 : CertTree := (.conflictDup 0 2 4 6)
theorem t12412_ok : checkTreeNode 12 85 8 [1,7,3,0,2,6,0,0,0,5,4] [] [] t12412 = true := by
  decide +kernel
def t12411 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t12411_ok : checkTreeNode 12 85 8 [1,0,3,0,2,6,0,0,0,5,4] [7] [] t12411 = true := by
  decide +kernel
def t12410 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t12410_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,0,5,7,6,4] [] [] t12410 = true := by
  decide +kernel
def t12409 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t12409_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,7,5,0,6,4] [] [] t12409 = true := by
  decide +kernel
def t12408 : CertTree := (.dual 10000 [(500,p 0xb96941320e610728d1883162882),(833,p 0xb96941320e610728d18830e1882),(667,p 0x4a521ce70e1882)] [])
theorem t12408_ok : checkTreeNode 12 85 8 [1,0,3,0,2,7,0,5,0,6,4] [] [] t12408 = true := by
  decide +kernel
def t12407 : CertTree := (.conflictDup 2 4 9 11)
theorem t12407_ok : checkTreeNode 12 85 8 [1,0,3,7,2,0,0,5,0,6,4] [] [] t12407 = true := by
  decide +kernel
def t12406 : CertTree := (.conflictDup 1 3 9 11)
theorem t12406_ok : checkTreeNode 12 85 8 [1,7,3,0,2,0,0,5,0,6,4] [] [] t12406 = true := by
  decide +kernel
def t12405 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12405_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,0,5,0,6,4] [7] [] t12405 = true := by
  decide +kernel
def t12404 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12404_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,5,0,7,6,4] [] [] t12404 = true := by
  decide +kernel
def t12403 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t12403_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,5,7,0,6,4] [] [] t12403 = true := by
  decide +kernel
def t12402 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12402_ok : checkTreeNode 12 85 8 [1,0,3,0,2,7,5,0,0,6,4] [] [] t12402 = true := by
  decide +kernel
def t12401 : CertTree := (.conflictDup 2 4 9 11)
theorem t12401_ok : checkTreeNode 12 85 8 [1,0,3,7,2,0,5,0,0,6,4] [] [] t12401 = true := by
  decide +kernel
def t12400 : CertTree := (.conflictDup 1 3 9 11)
theorem t12400_ok : checkTreeNode 12 85 8 [1,7,3,0,2,0,5,0,0,6,4] [] [] t12400 = true := by
  decide +kernel
def t12399 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12399_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,5,0,0,6,4] [7] [] t12399 = true := by
  decide +kernel
def t12398 : CertTree := (.branch false t25398 [(1,t25399),(3,t25400),(6,t25401),(7,t25402),(8,t25403)])
theorem t12398_ok : checkTreeNode 12 85 8 [1,0,3,0,2,5,0,0,0,6,4] [] [] t12398 = true := by
  dsimp only [t12398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25398_ok,t25399_ok,t25400_ok,t25401_ok,t25402_ok,t25403_ok]
  decide +kernel
def t12397 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12397_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,0,7,4,5] [] [] t12397 = true := by
  decide +kernel
def t12396 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t12396_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,7,0,4,5] [] [] t12396 = true := by
  decide +kernel
def t12395 : CertTree := (.conflictDup 4 6 9 11)
theorem t12395_ok : checkTreeNode 12 85 8 [1,0,3,0,2,7,6,0,0,4,5] [] [] t12395 = true := by
  decide +kernel
def t12394 : CertTree := (.conflictDup 3 5 9 11)
theorem t12394_ok : checkTreeNode 12 85 8 [1,0,3,7,2,0,6,0,0,4,5] [] [] t12394 = true := by
  decide +kernel
def t12393 : CertTree := (.dual 10000 [(714,p 0xbae520e44831468c41852082902),(715,p 0x2e890838f1cc5162906),(714,p 0x1321081a318a),(1428,p 0x264210)] [])
theorem t12393_ok : checkTreeNode 12 85 8 [1,7,3,0,2,0,6,0,0,4,5] [] [] t12393 = true := by
  decide +kernel
def t12392 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12392_ok : checkTreeNode 12 85 8 [1,0,3,0,2,0,6,0,0,4,5] [7] [] t12392 = true := by
  decide +kernel
def t5284 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5284_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,0,6,5,4] [] [] t5284 = true := by
  decide +kernel
def t5283 : CertTree := (.branch false t12423 [(1,t12424),(3,t12425),(5,t12426),(6,t12427),(8,t12428)])
theorem t5283_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,6,0,5,4] [] [] t5283 = true := by
  dsimp only [t5283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12423_ok,t12424_ok,t12425_ok,t12426_ok,t12427_ok,t12428_ok]
  decide +kernel
def t5282 : CertTree := (.branch false t12417 [(1,t12418),(3,t12419),(5,t12420),(7,t12421),(8,t12422)])
theorem t5282_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,6,0,0,5,4] [] [] t5282 = true := by
  dsimp only [t5282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12417_ok,t12418_ok,t12419_ok,t12420_ok,t12421_ok,t12422_ok]
  decide +kernel
def t5281 : CertTree := (.branch false t12411 [(1,t12412),(3,t12413),(6,t12414),(7,t12415),(8,t12416)])
theorem t5281_ok : checkTreeNode 12 85 7 [1,0,3,0,2,6,0,0,0,5,4] [] [] t5281 = true := by
  dsimp only [t5281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12411_ok,t12412_ok,t12413_ok,t12414_ok,t12415_ok,t12416_ok]
  decide +kernel
def t5280 : CertTree := (.conflictDup 2 4 9 11)
theorem t5280_ok : checkTreeNode 12 85 7 [1,0,3,6,2,0,0,0,0,5,4] [] [] t5280 = true := by
  decide +kernel
def t5279 : CertTree := (.conflictDup 1 3 9 11)
theorem t5279_ok : checkTreeNode 12 85 7 [1,6,3,0,2,0,0,0,0,5,4] [] [] t5279 = true := by
  decide +kernel
def t5278 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5278_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,0,0,5,4] [6] [] t5278 = true := by
  decide +kernel
def t5277 : CertTree := (.branch false t12405 [(1,t12406),(3,t12407),(5,t12408),(6,t12409),(8,t12410)])
theorem t5277_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,5,0,6,4] [] [] t5277 = true := by
  dsimp only [t5277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12405_ok,t12406_ok,t12407_ok,t12408_ok,t12409_ok,t12410_ok]
  decide +kernel
def t5276 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t5276_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,5,6,0,4] [] [] t5276 = true := by
  decide +kernel
def t5275 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t5275_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,6,5,0,0,4] [] [] t5275 = true := by
  decide +kernel
def t5274 : CertTree := (.dual 10000 [(833,p 0x2eb96941324e610728d1883162882),(417,p 0x2eb96941320e610728b14830e1882),(417,p 0x2e4a521ce70e1882)] [])
theorem t5274_ok : checkTreeNode 12 85 7 [1,0,3,0,2,6,0,5,0,0,4] [] [] t5274 = true := by
  decide +kernel
def t5273 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t5273_ok : checkTreeNode 12 85 7 [1,0,3,6,2,0,0,5,0,0,4] [] [] t5273 = true := by
  decide +kernel
def t5272 : CertTree := (.dual 8 [(1,p 0x2eb96941344831458a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t5272_ok : checkTreeNode 12 85 7 [1,6,3,0,2,0,0,5,0,0,4] [] [] t5272 = true := by
  decide +kernel
def t5271 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t5271_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,5,0,0,4] [6] [] t5271 = true := by
  decide +kernel
def t5270 : CertTree := (.branch false t12399 [(1,t12400),(3,t12401),(5,t12402),(7,t12403),(8,t12404)])
theorem t5270_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,5,0,0,6,4] [] [] t5270 = true := by
  dsimp only [t5270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12399_ok,t12400_ok,t12401_ok,t12402_ok,t12403_ok,t12404_ok]
  decide +kernel
def t5269 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5269_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,5,0,6,0,4] [] [] t5269 = true := by
  decide +kernel
def t5268 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t5268_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,5,6,0,0,4] [] [] t5268 = true := by
  decide +kernel
def t5267 : CertTree := (.dual 10002 [(336,p 0x2ebae5a0e290614828f1c831a3082),(201,p 0x2ebae520e250612828f18831a3082),(537,p 0xbaea90838d14830e1882),(604,p 0x5d321080e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t5267_ok : checkTreeNode 12 85 7 [1,0,3,0,2,6,5,0,0,0,4] [] [] t5267 = true := by
  decide +kernel
def t5266 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5266_ok : checkTreeNode 12 85 7 [1,0,3,6,2,0,5,0,0,0,4] [] [] t5266 = true := by
  decide +kernel
def t5265 : CertTree := (.dual 10000 [(588,p 0x2ebae520e44831468a41852082902),(1177,p 0xbae990838f1cc5162906),(588,p 0x174d121071a318a)] [])
theorem t5265_ok : checkTreeNode 12 85 7 [1,6,3,0,2,0,5,0,0,0,4] [] [] t5265 = true := by
  decide +kernel
def t5264 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5264_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,5,0,0,0,4] [6] [] t5264 = true := by
  decide +kernel
def t5263 : CertTree := (.advance 4 6 t12398)
theorem t5263_ok : checkTreeNode 12 85 7 [1,0,3,0,2,5,0,0,0,6,4] [] [] t5263 = true := by
  dsimp only [t5263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12398_ok]
  decide +kernel
def t5262 : CertTree := (.dual 10003 [(313,p 0x2e5a925d728e612728f1c831a3082),(312,p 0x2e5a925d320e610728d1883122082),(625,p 0x2e5a925511ce60e728d14830e1882),(312,p 0x2e5a924cf1ce60e1882),(313,p 0xb94a4911ce70e1882)] [])
theorem t5262_ok : checkTreeNode 12 85 7 [1,0,3,0,2,5,0,0,6,0,4] [] [] t5262 = true := by
  decide +kernel
def t5261 : CertTree := (.dual 10000 [(833,p 0x2eb96941324e610728d1883162882),(417,p 0x2eb96941320e610728b14830e1882),(417,p 0x2e4a521ce70e1882)] [])
theorem t5261_ok : checkTreeNode 12 85 7 [1,0,3,0,2,5,0,6,0,0,4] [] [] t5261 = true := by
  decide +kernel
def t5260 : CertTree := (.dual 10000 [(116,p 0x2ebae5a0e250612828f1c831a3082),(349,p 0x2ebae4a0e210610828d1883161882),(465,p 0x2ebae420e210610828d18830e1882),(465,p 0xbae990838d14830e1882),(233,p 0xbae4a1014840e1882),(698,p 0x5d321080e1082)] [])
theorem t5260_ok : checkTreeNode 12 85 7 [1,0,3,0,2,5,6,0,0,0,4] [] [] t5260 = true := by
  decide +kernel
def t5259 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t5259_ok : checkTreeNode 12 85 7 [1,0,3,6,2,5,0,0,0,0,4] [] [] t5259 = true := by
  decide +kernel
def t5258 : CertTree := (.conflictDup 0 2 4 6)
theorem t5258_ok : checkTreeNode 12 85 7 [1,6,3,0,2,5,0,0,0,0,4] [] [] t5258 = true := by
  decide +kernel
def t5257 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5257_ok : checkTreeNode 12 85 7 [1,0,3,0,2,5,0,0,0,0,4] [6] [] t5257 = true := by
  decide +kernel
def t5256 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5256_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,0,6,4,5] [] [] t5256 = true := by
  decide +kernel
def t5255 : CertTree := (.dual 10002 [(119,p 0x172d282e890628d1883162882),(595,p 0x172d282a890628d1883162882),(119,p 0x172d282a890628b1483162882),(477,p 0x172d2822890628b14830e1882),(357,p 0x4a523cd18c50e1882)] [])
theorem t5255_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,6,0,4,5] [] [] t5255 = true := by
  decide +kernel
def t5254 : CertTree := (.branch false t12392 [(1,t12393),(3,t12394),(5,t12395),(7,t12396),(8,t12397)])
theorem t5254_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,6,0,0,4,5] [] [] t5254 = true := by
  dsimp only [t5254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12392_ok,t12393_ok,t12394_ok,t12395_ok,t12396_ok,t12397_ok]
  decide +kernel
def t5253 : CertTree := (.dual 10002 [(319,p 0x175d728e614728f1c831a3082),(277,p 0x175d320e610728d1883162882),(42,p 0x175d120e610728d14830e1882),(639,p 0x175511ce60e728b14830e1882),(468,p 0x4d11ce70e1882)] [])
theorem t5253_ok : checkTreeNode 12 85 7 [1,0,3,0,2,6,0,0,0,4,5] [] [] t5253 = true := by
  decide +kernel
def t5252 : CertTree := (.conflictDup 2 4 9 11)
theorem t5252_ok : checkTreeNode 12 85 7 [1,0,3,6,2,0,0,0,0,4,5] [] [] t5252 = true := by
  decide +kernel
def t5251 : CertTree := (.conflictDup 1 3 9 11)
theorem t5251_ok : checkTreeNode 12 85 7 [1,6,3,0,2,0,0,0,0,4,5] [] [] t5251 = true := by
  decide +kernel
def t5250 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5250_ok : checkTreeNode 12 85 7 [1,0,3,0,2,0,0,0,0,4,5] [6] [] t5250 = true := by
  decide +kernel
def t1873 : CertTree := (.branch false t5278 [(1,t5279),(3,t5280),(5,t5281),(6,t5282),(7,t5283),(8,t5284)])
theorem t1873_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,0,5,4] [] [] t1873 = true := by
  dsimp only [t1873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5278_ok,t5279_ok,t5280_ok,t5281_ok,t5282_ok,t5283_ok,t5284_ok]
  decide +kernel
def t1872 : CertTree := (.dual 10002 [(455,p 0x5cb524baa990628d1883162882),(227,p 0x5cb524aa678e628b14830e1882),(454,p 0x5cb524aa278e628b14830e1882),(682,p 0x5cb5249a278e628b14830e1882),(227,p 0xb94a4933cd18c50e1882)] [])
theorem t1872_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,5,0,4] [] [] t1872 = true := by
  decide +kernel
def t1871 : CertTree := (.branch false t5271 [(1,t5272),(3,t5273),(5,t5274),(6,t5275),(8,t5276),(9,t5277)])
theorem t1871_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,5,0,0,4] [] [] t1871 = true := by
  dsimp only [t1871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5271_ok,t5272_ok,t5273_ok,t5274_ok,t5275_ok,t5276_ok,t5277_ok]
  decide +kernel
def t1870 : CertTree := (.branch false t5264 [(1,t5265),(3,t5266),(5,t5267),(7,t5268),(8,t5269),(9,t5270)])
theorem t1870_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,5,0,0,0,4] [] [] t1870 = true := by
  dsimp only [t1870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5264_ok,t5265_ok,t5266_ok,t5267_ok,t5268_ok,t5269_ok,t5270_ok]
  decide +kernel
def t1869 : CertTree := (.branch false t5257 [(1,t5258),(3,t5259),(6,t5260),(7,t5261),(8,t5262),(9,t5263)])
theorem t1869_ok : checkTreeNode 12 85 6 [1,0,3,0,2,5,0,0,0,0,4] [] [] t1869 = true := by
  dsimp only [t1869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5257_ok,t5258_ok,t5259_ok,t5260_ok,t5261_ok,t5262_ok,t5263_ok]
  decide +kernel
def t1868 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t1868_ok : checkTreeNode 12 85 6 [1,0,3,5,2,0,0,0,0,0,4] [] [] t1868 = true := by
  decide +kernel
def t1867 : CertTree := (.dual 9999 [(1034,p 0x5d755344731458a41852082902),(345,p 0x5d34d13463142108),(1380,p 0x5d344f3463142108),(689,p 0xba689e318c),(690,p 0x2689e318c),(345,p 0x94a439ce)] [])
theorem t1867_ok : checkTreeNode 12 85 6 [1,5,3,0,2,0,0,0,0,0,4] [] [] t1867 = true := by
  decide +kernel
def t1866 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1866_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,0,0,4] [5] [] t1866 = true := by
  decide +kernel
def t1865 : CertTree := (.branch false t5250 [(1,t5251),(3,t5252),(5,t5253),(6,t5254),(7,t5255),(8,t5256)])
theorem t1865_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,0,4,5] [] [] t1865 = true := by
  dsimp only [t1865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5250_ok,t5251_ok,t5252_ok,t5253_ok,t5254_ok,t5255_ok,t5256_ok]
  decide +kernel
def t1864 : CertTree := (.dual 10000 [(833,p 0xb96b50b5a4baa890628d1883162882),(834,p 0x2e5ad42d692689e398a14840e1882)] [])
theorem t1864_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,5,4,0] [] [] t1864 = true := by
  decide +kernel
def t1863 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a890628d1883162882),(834,p 0x2e5ad45c94a089e398a14840e1882)] [])
theorem t1863_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,5,0,4,0] [] [] t1863 = true := by
  decide +kernel
def t1862 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628d1883162882),(834,p 0x2e5ad45d321071e398a14840e1882)] [])
theorem t1862_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,5,0,0,4,0] [] [] t1862 = true := by
  decide +kernel
def t1861 : CertTree := (.dual 10000 [(833,p 0xb96b5175d520e610728d1883162882),(834,p 0x2e5ad45d344739839ca14840e1882)] [])
theorem t1861_ok : checkTreeNode 12 85 6 [1,0,3,0,2,5,0,0,0,4,0] [] [] t1861 = true := by
  decide +kernel
def t1860 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1860_ok : checkTreeNode 12 85 6 [1,0,3,5,2,0,0,0,0,4,0] [] [] t1860 = true := by
  decide +kernel
def t1859 : CertTree := (.dual 10004 [(435,p 0xb96b5175d74c831478c41852082902),(435,p 0xb96b5175d544731458a41852082902),(1739,p 0xb96b51344f3463142108)] [])
theorem t1859_ok : checkTreeNode 12 85 6 [1,5,3,0,2,0,0,0,0,4,0] [] [] t1859 = true := by
  decide +kernel
def t1858 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1858_ok : checkTreeNode 12 85 6 [1,0,3,0,2,0,0,0,0,4,0] [5] [] t1858 = true := by
  decide +kernel
def t508 : CertTree := (.branch false t1866 [(1,t1867),(3,t1868),(5,t1869),(6,t1870),(7,t1871),(8,t1872),(9,t1873)])
theorem t508_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,0,0,0,0,4] [] [] t508 = true := by
  dsimp only [t508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1866_ok,t1867_ok,t1868_ok,t1869_ok,t1870_ok,t1871_ok,t1872_ok,t1873_ok]
  decide +kernel
def t507 : CertTree := (.branch false t1858 [(1,t1859),(3,t1860),(5,t1861),(6,t1862),(7,t1863),(8,t1864),(10,t1865)])
theorem t507_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,0,0,0,4,0] [] [] t507 = true := by
  dsimp only [t507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1858_ok,t1859_ok,t1860_ok,t1861_ok,t1862_ok,t1863_ok,t1864_ok,t1865_ok]
  decide +kernel
def t506 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t506_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,0,0,4,0,0] [] [] t506 = true := by
  decide +kernel
def t505 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t505_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,0,4,0,0,0] [] [] t505 = true := by
  decide +kernel
def t504 : CertTree := (.dual 10000 [(139,p 0x175d75cb41c990628f1883162882),(139,p 0x175d75cb41c890628f1883162882),(416,p 0x175d75cb41c890628d1883162882),(695,p 0x175d74c841c78e628b14830e1882),(417,p 0x2ebaa890838f18c50e1882),(416,p 0x2e5294)] [])
theorem t504_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,4,0,0,0,0] [] [] t504 = true := by
  decide +kernel
def t503 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t503_ok : checkTreeNode 12 85 5 [1,0,3,0,2,4,0,0,0,0,0] [] [] t503 = true := by
  decide +kernel
def t502 : CertTree := (.dual 48 [(2,p 0x175d75d74c8314398818c3162882),(1,p 0xbaebae9a2398a18c4122082),(2,p 0xbaebae8a2398a18c4122082),(3,p 0x5d75d144f18c50e1882),(1,p 0x2e5a9444f18c60a1082),(15,p 0x5ad6)] [])
theorem t502_ok : checkTreeNode 12 85 5 [1,0,3,4,2,0,0,0,0,0,0] [] [] t502 = true := by
  decide +kernel
def t501 : CertTree := (.dual 9999 [(588,p 0x175d75d74c831478c41852082902),(294,p 0x175d75d544831468c41852082902),(147,p 0x5d75d144f1cc5162906),(368,p 0xbaeba279a318a),(221,p 0xbae9a279a318a),(735,p 0x2e5294),(2647,p 0x5ad6)] [])
theorem t501_ok : checkTreeNode 12 85 5 [1,4,3,0,2,0,0,0,0,0,0] [] [] t501 = true := by
  decide +kernel
def t500 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f1883162882),(1,p 0x2ebaeba688e628d1483122082),(2,p 0x2ebaeba288e628d1083122082),(3,p 0xbaeba289e318a14840e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t500_ok : checkTreeNode 12 85 5 [1,0,3,0,2,0,0,0,0,0,0] [4] [] t500 = true := by
  decide +kernel
def t94 : CertTree := (.dual 9998 [(294,p 0x2ebaebae51cc28e52279a3082),(294,p 0x2ebaebaa49cc24e51e69a3082),(294,p 0x2ebae9a239cc1ce51a38e1882),(294,p 0x2ebae99e39cc1ce51a38e1882),(883,p 0x5d74c842038a1082),(882,p 0x2e5294)] [])
theorem t94_ok : checkTreeNode 12 85 4 [1,0,0,0,2,3,0,0,0,0,0] [] [] t94 = true := by
  decide +kernel
def t93 : CertTree := (.dual 10002 [(531,p 0x2ebaebae99062873106962882),(439,p 0x2ebaeba688e62873106962882),(151,p 0x2ebaea9e68c628631048a1082),(19,p 0xbaeba679a318a18c40a1082),(15,p 0xbaeaa679a318a18c40a1082),(19,p 0xbaeaa279a318a18c40a1082),(351,p 0x175d544f18c60a1082),(195,p 0x2e5a9444f18c60a1082),(20,p 0xb96a50f18c60a1082),(317,p 0x2e5a941ce70a1082),(34,p 0x172d4a0a1082)] [])
theorem t93_ok : checkTreeNode 12 85 4 [1,0,0,3,2,0,0,0,0,0,0] [] [] t93 = true := by
  decide +kernel
def t92 : CertTree := (.branch false t500 [(1,t501),(3,t502),(5,t503),(6,t504),(7,t505),(8,t506),(9,t507),(10,t508)])
theorem t92_ok : checkTreeNode 12 85 4 [1,0,3,0,2,0,0,0,0,0,0] [] [] t92 = true := by
  dsimp only [t92, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t500_ok,t501_ok,t502_ok,t503_ok,t504_ok,t505_ok,t506_ok,t507_ok,t508_ok]
  decide +kernel
end Pure12L85
