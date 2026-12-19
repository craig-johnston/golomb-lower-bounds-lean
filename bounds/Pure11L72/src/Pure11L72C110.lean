import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230377 : CertTree := (.conflictDup 0 4 6 9)
theorem t230377_ok : checkTreeNode 11 72 19 [1,10,6,8,13,2,18,3,4,5] [] [] t230377 = true := by
  decide +kernel
def t230376 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t230376_ok : checkTreeNode 11 72 19 [1,10,6,8,13,2,0,3,4,5] [18] [] t230376 = true := by
  decide +kernel
def t229918 : CertTree := (.branch false t230376 [(6,t230377)])
theorem t229918_ok : checkTreeNode 11 72 18 [1,10,6,8,13,2,0,3,4,5] [] [] t229918 = true := by
  dsimp only [t229918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230376_ok,t230377_ok]
  decide +kernel
def t228685 : CertTree := (.advance 0 3 t229918)
theorem t228685_ok : checkTreeNode 11 72 17 [1,10,6,8,13,2,0,3,4,5] [] [] t228685 = true := by
  dsimp only [t228685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229918_ok]
  decide +kernel
def t226200 : CertTree := (.advance 1 3 t228685)
theorem t226200_ok : checkTreeNode 11 72 16 [1,10,6,8,13,2,0,3,4,5] [] [] t226200 = true := by
  dsimp only [t226200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228685_ok]
  decide +kernel
def t221180 : CertTree := (.advance 4 6 t226200)
theorem t221180_ok : checkTreeNode 11 72 15 [1,10,6,8,13,2,0,3,4,5] [] [] t221180 = true := by
  dsimp only [t221180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226200_ok]
  decide +kernel
def t221179 : CertTree := (.conflictDup 5 7 7 10)
theorem t221179_ok : checkTreeNode 11 72 15 [1,5,12,11,8,2,14,3,4,9] [] [] t221179 = true := by
  decide +kernel
def t221178 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221178_ok : checkTreeNode 11 72 15 [1,5,12,11,8,2,0,3,4,9] [14] [] t221178 = true := by
  decide +kernel
def t221177 : CertTree := (.conflictDup 3 5 6 8)
theorem t221177_ok : checkTreeNode 11 72 15 [1,9,11,13,4,2,14,3,5,7] [] [] t221177 = true := by
  decide +kernel
def t221176 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221176_ok : checkTreeNode 11 72 15 [1,9,11,13,4,2,0,3,5,7] [14] [] t221176 = true := by
  decide +kernel
def t209654 : CertTree := (.conflictDup 2 5 6 10)
theorem t209654_ok : checkTreeNode 11 72 14 [1,0,11,6,8,2,13,3,4,5] [] [] t209654 = true := by
  decide +kernel
def t209653 : CertTree := (.conflictDup 0 2 3 5)
theorem t209653_ok : checkTreeNode 11 72 14 [1,13,11,6,8,2,0,3,4,5] [] [] t209653 = true := by
  decide +kernel
def t209652 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209652_ok : checkTreeNode 11 72 14 [1,0,11,6,8,2,0,3,4,5] [13] [] t209652 = true := by
  decide +kernel
def t209651 : CertTree := (.conflictDup 0 4 6 10)
theorem t209651_ok : checkTreeNode 11 72 14 [1,10,8,6,0,2,13,3,4,5] [] [] t209651 = true := by
  decide +kernel
def t209650 : CertTree := (.conflictDup 0 3 3 5)
theorem t209650_ok : checkTreeNode 11 72 14 [1,10,8,6,13,2,0,3,4,5] [] [] t209650 = true := by
  decide +kernel
def t209649 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t209649_ok : checkTreeNode 11 72 14 [1,10,8,6,0,2,0,3,4,5] [13] [] t209649 = true := by
  decide +kernel
def t209648 : CertTree := (.conflictDup 2 5 6 10)
theorem t209648_ok : checkTreeNode 11 72 14 [1,0,6,11,8,2,13,3,4,5] [] [] t209648 = true := by
  decide +kernel
def t209647 : CertTree := (.conflictDup 1 3 3 5)
theorem t209647_ok : checkTreeNode 11 72 14 [1,13,6,11,8,2,0,3,4,5] [] [] t209647 = true := by
  decide +kernel
def t209646 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209646_ok : checkTreeNode 11 72 14 [1,0,6,11,8,2,0,3,4,5] [13] [] t209646 = true := by
  decide +kernel
def t209645 : CertTree := (.conflictDup 0 4 6 10)
theorem t209645_ok : checkTreeNode 11 72 14 [1,10,6,8,0,2,13,3,4,5] [] [] t209645 = true := by
  decide +kernel
def t209644 : CertTree := (.advance 2 4 t221180)
theorem t209644_ok : checkTreeNode 11 72 14 [1,10,6,8,13,2,0,3,4,5] [] [] t209644 = true := by
  dsimp only [t209644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221180_ok]
  decide +kernel
def t209643 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t209643_ok : checkTreeNode 11 72 14 [1,10,6,8,0,2,0,3,4,5] [13] [] t209643 = true := by
  decide +kernel
def t209642 : CertTree := (.conflictDup 5 7 7 10)
theorem t209642_ok : checkTreeNode 11 72 14 [1,5,0,10,9,2,13,3,4,8] [] [] t209642 = true := by
  decide +kernel
def t209641 : CertTree := (.conflictDup 0 3 3 5)
theorem t209641_ok : checkTreeNode 11 72 14 [1,5,13,10,9,2,0,3,4,8] [] [] t209641 = true := by
  decide +kernel
def t209640 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209640_ok : checkTreeNode 11 72 14 [1,5,0,10,9,2,0,3,4,8] [13] [] t209640 = true := by
  decide +kernel
def t209639 : CertTree := (.branch false t221178 [(6,t221179)])
theorem t209639_ok : checkTreeNode 11 72 14 [1,5,12,11,8,2,0,3,4,9] [] [] t209639 = true := by
  dsimp only [t209639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221178_ok,t221179_ok]
  decide +kernel
def t209638 : CertTree := (.conflictDup 5 7 7 10)
theorem t209638_ok : checkTreeNode 11 72 14 [1,8,11,0,4,2,13,3,7,5] [] [] t209638 = true := by
  decide +kernel
def t209637 : CertTree := (.conflictDup 1 3 3 6)
theorem t209637_ok : checkTreeNode 11 72 14 [1,8,11,13,4,2,0,3,7,5] [] [] t209637 = true := by
  decide +kernel
def t209636 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t209636_ok : checkTreeNode 11 72 14 [1,8,11,0,4,2,0,3,7,5] [13] [] t209636 = true := by
  decide +kernel
def t209635 : CertTree := (.conflictDup 5 7 7 10)
theorem t209635_ok : checkTreeNode 11 72 14 [1,10,9,0,4,2,13,3,5,7] [] [] t209635 = true := by
  decide +kernel
def t209634 : CertTree := (.conflictDup 1 3 3 6)
theorem t209634_ok : checkTreeNode 11 72 14 [1,10,9,13,4,2,0,3,5,7] [] [] t209634 = true := by
  decide +kernel
def t209633 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209633_ok : checkTreeNode 11 72 14 [1,10,9,0,4,2,0,3,5,7] [13] [] t209633 = true := by
  decide +kernel
def t209632 : CertTree := (.conflictDup 5 7 7 10)
theorem t209632_ok : checkTreeNode 11 72 14 [1,9,11,0,4,2,13,3,5,7] [] [] t209632 = true := by
  decide +kernel
def t209631 : CertTree := (.branch false t221176 [(6,t221177)])
theorem t209631_ok : checkTreeNode 11 72 14 [1,9,11,13,4,2,0,3,5,7] [] [] t209631 = true := by
  dsimp only [t209631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221176_ok,t221177_ok]
  decide +kernel
def t209630 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209630_ok : checkTreeNode 11 72 14 [1,9,11,0,4,2,0,3,5,7] [13] [] t209630 = true := by
  decide +kernel
def t187354 : CertTree := (.branch false t209652 [(1,t209653),(6,t209654)])
theorem t187354_ok : checkTreeNode 11 72 13 [1,0,11,6,8,2,0,3,4,5] [] [] t187354 = true := by
  dsimp only [t187354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209652_ok,t209653_ok,t209654_ok]
  decide +kernel
def t187353 : CertTree := (.branch false t209649 [(4,t209650),(6,t209651)])
theorem t187353_ok : checkTreeNode 11 72 13 [1,10,8,6,0,2,0,3,4,5] [] [] t187353 = true := by
  dsimp only [t187353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209649_ok,t209650_ok,t209651_ok]
  decide +kernel
def t187352 : CertTree := (.branch false t209646 [(1,t209647),(6,t209648)])
theorem t187352_ok : checkTreeNode 11 72 13 [1,0,6,11,8,2,0,3,4,5] [] [] t187352 = true := by
  dsimp only [t187352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209646_ok,t209647_ok,t209648_ok]
  decide +kernel
def t187351 : CertTree := (.branch false t209643 [(4,t209644),(6,t209645)])
theorem t187351_ok : checkTreeNode 11 72 13 [1,10,6,8,0,2,0,3,4,5] [] [] t187351 = true := by
  dsimp only [t187351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209643_ok,t209644_ok,t209645_ok]
  decide +kernel
def t187350 : CertTree := (.conflictDup 0 4 6 10)
theorem t187350_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,12,3,4,6] [] [] t187350 = true := by
  decide +kernel
def t187349 : CertTree := (.conflictDup 1 3 3 6)
theorem t187349_ok : checkTreeNode 11 72 13 [1,8,11,5,12,2,0,3,4,6] [] [] t187349 = true := by
  decide +kernel
def t187348 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187348_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,0,3,4,6] [12] [] t187348 = true := by
  decide +kernel
def t187347 : CertTree := (.branch false t209640 [(2,t209641),(6,t209642)])
theorem t187347_ok : checkTreeNode 11 72 13 [1,5,0,10,9,2,0,3,4,8] [] [] t187347 = true := by
  dsimp only [t187347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209640_ok,t209641_ok,t209642_ok]
  decide +kernel
def t187346 : CertTree := (.conflictDup 3 5 6 9)
theorem t187346_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,12,3,4,9] [] [] t187346 = true := by
  decide +kernel
def t187345 : CertTree := (.advance 8 10 t209639)
theorem t187345_ok : checkTreeNode 11 72 13 [1,5,12,11,8,2,0,3,4,9] [] [] t187345 = true := by
  dsimp only [t187345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209639_ok]
  decide +kernel
def t187344 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187344_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,0,3,4,9] [12] [] t187344 = true := by
  decide +kernel
def t187343 : CertTree := (.branch false t209636 [(3,t209637),(6,t209638)])
theorem t187343_ok : checkTreeNode 11 72 13 [1,8,11,0,4,2,0,3,7,5] [] [] t187343 = true := by
  dsimp only [t187343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209636_ok,t209637_ok,t209638_ok]
  decide +kernel
def t187342 : CertTree := (.branch false t209633 [(3,t209634),(6,t209635)])
theorem t187342_ok : checkTreeNode 11 72 13 [1,10,9,0,4,2,0,3,5,7] [] [] t187342 = true := by
  dsimp only [t187342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209633_ok,t209634_ok,t209635_ok]
  decide +kernel
def t187341 : CertTree := (.branch false t209630 [(3,t209631),(6,t209632)])
theorem t187341_ok : checkTreeNode 11 72 13 [1,9,11,0,4,2,0,3,5,7] [] [] t187341 = true := by
  dsimp only [t187341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209630_ok,t209631_ok,t209632_ok]
  decide +kernel
def t156423 : CertTree := (.conflictDup 3 5 6 8)
theorem t156423_ok : checkTreeNode 11 72 12 [1,0,0,6,8,2,11,3,4,5] [] [] t156423 = true := by
  decide +kernel
def t156422 : CertTree := (.advance 7 10 t187354)
theorem t156422_ok : checkTreeNode 11 72 12 [1,0,11,6,8,2,0,3,4,5] [] [] t156422 = true := by
  dsimp only [t156422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187354_ok]
  decide +kernel
def t156421 : CertTree := (.conflictDup 0 2 7 10)
theorem t156421_ok : checkTreeNode 11 72 12 [1,11,0,6,8,2,0,3,4,5] [] [] t156421 = true := by
  decide +kernel
def t156420 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t156420_ok : checkTreeNode 11 72 12 [1,0,0,6,8,2,0,3,4,5] [11] [] t156420 = true := by
  decide +kernel
def t156419 : CertTree := (.advance 7 10 t187353)
theorem t156419_ok : checkTreeNode 11 72 12 [1,10,8,6,0,2,0,3,4,5] [] [] t156419 = true := by
  dsimp only [t156419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187353_ok]
  decide +kernel
def t156418 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t156418_ok : checkTreeNode 11 72 12 [1,0,6,0,8,2,11,3,4,5] [] [] t156418 = true := by
  decide +kernel
def t156417 : CertTree := (.advance 7 10 t187352)
theorem t156417_ok : checkTreeNode 11 72 12 [1,0,6,11,8,2,0,3,4,5] [] [] t156417 = true := by
  dsimp only [t156417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187352_ok]
  decide +kernel
def t156416 : CertTree := (.conflictDup 0 2 7 10)
theorem t156416_ok : checkTreeNode 11 72 12 [1,11,6,0,8,2,0,3,4,5] [] [] t156416 = true := by
  decide +kernel
def t156415 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t156415_ok : checkTreeNode 11 72 12 [1,0,6,0,8,2,0,3,4,5] [11] [] t156415 = true := by
  decide +kernel
def t156414 : CertTree := (.advance 7 10 t187351)
theorem t156414_ok : checkTreeNode 11 72 12 [1,10,6,8,0,2,0,3,4,5] [] [] t156414 = true := by
  dsimp only [t156414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187351_ok]
  decide +kernel
def t156413 : CertTree := (.conflictDup 5 7 7 10)
theorem t156413_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,11,3,4,6] [] [] t156413 = true := by
  decide +kernel
def t156412 : CertTree := (.conflictDup 4 6 7 10)
theorem t156412_ok : checkTreeNode 11 72 12 [1,8,0,5,11,2,0,3,4,6] [] [] t156412 = true := by
  decide +kernel
def t156411 : CertTree := (.branch false t187348 [(4,t187349),(6,t187350)])
theorem t156411_ok : checkTreeNode 11 72 12 [1,8,11,5,0,2,0,3,4,6] [] [] t156411 = true := by
  dsimp only [t156411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187348_ok,t187349_ok,t187350_ok]
  decide +kernel
def t156410 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156410_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,0,3,4,6] [11] [] t156410 = true := by
  decide +kernel
def t156409 : CertTree := (.advance 8 10 t187347)
theorem t156409_ok : checkTreeNode 11 72 12 [1,5,0,10,9,2,0,3,4,8] [] [] t156409 = true := by
  dsimp only [t156409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187347_ok]
  decide +kernel
def t156408 : CertTree := (.conflictDup 5 7 8 10)
theorem t156408_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,11,3,4,9] [] [] t156408 = true := by
  decide +kernel
def t156407 : CertTree := (.branch false t187344 [(2,t187345),(6,t187346)])
theorem t156407_ok : checkTreeNode 11 72 12 [1,5,0,11,8,2,0,3,4,9] [] [] t156407 = true := by
  dsimp only [t156407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187344_ok,t187345_ok,t187346_ok]
  decide +kernel
def t156406 : CertTree := (.conflictDup 1 3 7 10)
theorem t156406_ok : checkTreeNode 11 72 12 [1,5,11,0,8,2,0,3,4,9] [] [] t156406 = true := by
  decide +kernel
def t156405 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156405_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,0,3,4,9] [11] [] t156405 = true := by
  decide +kernel
def t156404 : CertTree := (.conflictDup 5 7 8 10)
theorem t156404_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,11,3,4,9] [] [] t156404 = true := by
  decide +kernel
def t156403 : CertTree := (.conflictDup 1 3 7 10)
theorem t156403_ok : checkTreeNode 11 72 12 [1,5,11,8,10,2,0,3,4,9] [] [] t156403 = true := by
  decide +kernel
def t156402 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t156402_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,0,3,4,9] [11] [] t156402 = true := by
  decide +kernel
def t156401 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t156401_ok : checkTreeNode 11 72 12 [1,8,0,0,4,2,11,3,7,5] [] [] t156401 = true := by
  decide +kernel
def t156400 : CertTree := (.conflictDup 3 5 7 10)
theorem t156400_ok : checkTreeNode 11 72 12 [1,8,0,11,4,2,0,3,7,5] [] [] t156400 = true := by
  decide +kernel
def t156399 : CertTree := (.advance 8 10 t187343)
theorem t156399_ok : checkTreeNode 11 72 12 [1,8,11,0,4,2,0,3,7,5] [] [] t156399 = true := by
  dsimp only [t156399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187343_ok]
  decide +kernel
def t156398 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t156398_ok : checkTreeNode 11 72 12 [1,8,0,0,4,2,0,3,7,5] [11] [] t156398 = true := by
  decide +kernel
def t156397 : CertTree := (.conflictDup 5 7 7 9)
theorem t156397_ok : checkTreeNode 11 72 12 [1,7,9,0,4,2,11,3,10,5] [] [] t156397 = true := by
  decide +kernel
def t156396 : CertTree := (.conflictDup 3 5 8 10)
theorem t156396_ok : checkTreeNode 11 72 12 [1,7,9,11,4,2,0,3,10,5] [] [] t156396 = true := by
  decide +kernel
def t156395 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t156395_ok : checkTreeNode 11 72 12 [1,7,9,0,4,2,0,3,10,5] [11] [] t156395 = true := by
  decide +kernel
def t156394 : CertTree := (.advance 8 10 t187342)
theorem t156394_ok : checkTreeNode 11 72 12 [1,10,9,0,4,2,0,3,5,7] [] [] t156394 = true := by
  dsimp only [t156394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187342_ok]
  decide +kernel
def t156393 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t156393_ok : checkTreeNode 11 72 12 [1,9,0,0,4,2,11,3,5,7] [] [] t156393 = true := by
  decide +kernel
def t156392 : CertTree := (.conflictDup 3 5 7 10)
theorem t156392_ok : checkTreeNode 11 72 12 [1,9,0,11,4,2,0,3,5,7] [] [] t156392 = true := by
  decide +kernel
def t156391 : CertTree := (.advance 8 10 t187341)
theorem t156391_ok : checkTreeNode 11 72 12 [1,9,11,0,4,2,0,3,5,7] [] [] t156391 = true := by
  dsimp only [t156391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187341_ok]
  decide +kernel
def t156390 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156390_ok : checkTreeNode 11 72 12 [1,9,0,0,4,2,0,3,5,7] [11] [] t156390 = true := by
  decide +kernel
def t119274 : CertTree := (.branch false t156420 [(1,t156421),(2,t156422),(6,t156423)])
theorem t119274_ok : checkTreeNode 11 72 11 [1,0,0,6,8,2,0,3,4,5] [] [] t119274 = true := by
  dsimp only [t119274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156420_ok,t156421_ok,t156422_ok,t156423_ok]
  decide +kernel
def t119273 : CertTree := (.conflictDup 5 7 7 10)
theorem t119273_ok : checkTreeNode 11 72 11 [1,0,8,6,0,2,10,3,4,5] [] [] t119273 = true := by
  decide +kernel
def t119272 : CertTree := (.conflictDup 4 6 7 10)
theorem t119272_ok : checkTreeNode 11 72 11 [1,0,8,6,10,2,0,3,4,5] [] [] t119272 = true := by
  decide +kernel
def t119271 : CertTree := (.advance 0 2 t156419)
theorem t119271_ok : checkTreeNode 11 72 11 [1,10,8,6,0,2,0,3,4,5] [] [] t119271 = true := by
  dsimp only [t119271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156419_ok]
  decide +kernel
def t119270 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119270_ok : checkTreeNode 11 72 11 [1,0,8,6,0,2,0,3,4,5] [10] [] t119270 = true := by
  decide +kernel
def t119269 : CertTree := (.branch false t156415 [(1,t156416),(3,t156417),(6,t156418)])
theorem t119269_ok : checkTreeNode 11 72 11 [1,0,6,0,8,2,0,3,4,5] [] [] t119269 = true := by
  dsimp only [t119269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156415_ok,t156416_ok,t156417_ok,t156418_ok]
  decide +kernel
def t119268 : CertTree := (.conflictDup 5 7 7 10)
theorem t119268_ok : checkTreeNode 11 72 11 [1,0,6,8,0,2,10,3,4,5] [] [] t119268 = true := by
  decide +kernel
def t119267 : CertTree := (.conflictDup 4 6 7 10)
theorem t119267_ok : checkTreeNode 11 72 11 [1,0,6,8,10,2,0,3,4,5] [] [] t119267 = true := by
  decide +kernel
def t119266 : CertTree := (.advance 0 2 t156414)
theorem t119266_ok : checkTreeNode 11 72 11 [1,10,6,8,0,2,0,3,4,5] [] [] t119266 = true := by
  dsimp only [t119266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156414_ok]
  decide +kernel
def t119265 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119265_ok : checkTreeNode 11 72 11 [1,0,6,8,0,2,0,3,4,5] [10] [] t119265 = true := by
  decide +kernel
def t119264 : CertTree := (.branch false t156410 [(2,t156411),(4,t156412),(6,t156413)])
theorem t119264_ok : checkTreeNode 11 72 11 [1,8,0,5,0,2,0,3,4,6] [] [] t119264 = true := by
  dsimp only [t119264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156410_ok,t156411_ok,t156412_ok,t156413_ok]
  decide +kernel
def t119263 : CertTree := (.conflictDup 5 7 8 10)
theorem t119263_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,10,3,4,8] [] [] t119263 = true := by
  decide +kernel
def t119262 : CertTree := (.advance 4 6 t156409)
theorem t119262_ok : checkTreeNode 11 72 11 [1,5,0,10,9,2,0,3,4,8] [] [] t119262 = true := by
  dsimp only [t119262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156409_ok]
  decide +kernel
def t119261 : CertTree := (.conflictDup 1 3 7 10)
theorem t119261_ok : checkTreeNode 11 72 11 [1,5,10,0,9,2,0,3,4,8] [] [] t119261 = true := by
  decide +kernel
def t119260 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119260_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,0,3,4,8] [10] [] t119260 = true := by
  decide +kernel
def t119259 : CertTree := (.conflictDup 5 7 8 10)
theorem t119259_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,10,3,4,8] [] [] t119259 = true := by
  decide +kernel
def t119258 : CertTree := (.conflictDup 4 6 8 10)
theorem t119258_ok : checkTreeNode 11 72 11 [1,5,0,9,10,2,0,3,4,8] [] [] t119258 = true := by
  decide +kernel
def t119257 : CertTree := (.conflictDup 1 3 7 10)
theorem t119257_ok : checkTreeNode 11 72 11 [1,5,10,9,0,2,0,3,4,8] [] [] t119257 = true := by
  decide +kernel
def t119256 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119256_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,0,3,4,8] [10] [] t119256 = true := by
  decide +kernel
def t119255 : CertTree := (.branch false t156405 [(2,t156406),(3,t156407),(6,t156408)])
theorem t119255_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,0,3,4,9] [] [] t119255 = true := by
  dsimp only [t119255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156405_ok,t156406_ok,t156407_ok,t156408_ok]
  decide +kernel
def t119254 : CertTree := (.conflictDup 6 8 8 10)
theorem t119254_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,3,4,9] [] [] t119254 = true := by
  decide +kernel
def t119253 : CertTree := (.branch false t156402 [(2,t156403),(6,t156404)])
theorem t119253_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,3,4,9] [] [] t119253 = true := by
  dsimp only [t119253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156402_ok,t156403_ok,t156404_ok]
  decide +kernel
def t119252 : CertTree := (.conflictDup 0 3 7 10)
theorem t119252_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,3,4,9] [] [] t119252 = true := by
  decide +kernel
def t119251 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119251_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,3,4,9] [10] [] t119251 = true := by
  decide +kernel
def t119250 : CertTree := (.conflictDup 3 5 7 10)
theorem t119250_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,3,4,10] [] [] t119250 = true := by
  decide +kernel
def t119249 : CertTree := (.conflictDup 3 5 6 9)
theorem t119249_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,10,3,4,0] [] [] t119249 = true := by
  decide +kernel
def t119248 : CertTree := (.dual 10000 [(385,p 0x15294914a41524e60e728739039c6),(1153,p 0x2a529229482641cc),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t119248_ok : checkTreeNode 11 72 11 [1,5,10,8,9,2,0,3,4,0] [] [] t119248 = true := by
  decide +kernel
def t119247 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t119247_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,3,4,0] [10] [] t119247 = true := by
  decide +kernel
def t119246 : CertTree := (.conflictDup 0 3 8 10)
theorem t119246_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,3,4,10] [] [] t119246 = true := by
  decide +kernel
def t119245 : CertTree := (.conflictDup 1 3 6 8)
theorem t119245_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,10,3,4,0] [] [] t119245 = true := by
  decide +kernel
def t119244 : CertTree := (.dual 10000 [(385,p 0x15294914a41524e60e728739039c6),(1153,p 0x2a529229482641cc),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t119244_ok : checkTreeNode 11 72 11 [1,5,8,10,9,2,0,3,4,0] [] [] t119244 = true := by
  decide +kernel
def t119243 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t119243_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,3,4,0] [10] [] t119243 = true := by
  decide +kernel
def t119242 : CertTree := (.branch false t156398 [(2,t156399),(3,t156400),(6,t156401)])
theorem t119242_ok : checkTreeNode 11 72 11 [1,8,0,0,4,2,0,3,7,5] [] [] t119242 = true := by
  dsimp only [t119242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156398_ok,t156399_ok,t156400_ok,t156401_ok]
  decide +kernel
def t119241 : CertTree := (.conflictDup 1 3 8 10)
theorem t119241_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,0,3,10,5] [] [] t119241 = true := by
  decide +kernel
def t119240 : CertTree := (.conflictDup 1 3 5 8)
theorem t119240_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,10,3,0,5] [] [] t119240 = true := by
  decide +kernel
def t119239 : CertTree := (.conflictDup 0 3 3 6)
theorem t119239_ok : checkTreeNode 11 72 11 [1,8,7,10,4,2,0,3,0,5] [] [] t119239 = true := by
  decide +kernel
def t119238 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t119238_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,0,3,0,5] [10] [] t119238 = true := by
  decide +kernel
def t119237 : CertTree := (.conflictDup 5 7 7 9)
theorem t119237_ok : checkTreeNode 11 72 11 [1,7,0,0,4,2,10,3,9,5] [] [] t119237 = true := by
  decide +kernel
def t119236 : CertTree := (.conflictDup 3 5 8 10)
theorem t119236_ok : checkTreeNode 11 72 11 [1,7,0,10,4,2,0,3,9,5] [] [] t119236 = true := by
  decide +kernel
def t119235 : CertTree := (.conflictDup 1 3 7 10)
theorem t119235_ok : checkTreeNode 11 72 11 [1,7,10,0,4,2,0,3,9,5] [] [] t119235 = true := by
  decide +kernel
def t119234 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119234_ok : checkTreeNode 11 72 11 [1,7,0,0,4,2,0,3,9,5] [10] [] t119234 = true := by
  decide +kernel
def t119233 : CertTree := (.conflictDup 3 6 8 10)
theorem t119233_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,0,3,10,5] [] [] t119233 = true := by
  decide +kernel
def t119232 : CertTree := (.conflictDup 3 5 6 8)
theorem t119232_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,10,3,0,5] [] [] t119232 = true := by
  decide +kernel
def t119231 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730939441c8)] [])
theorem t119231_ok : checkTreeNode 11 72 11 [1,7,10,9,4,2,0,3,0,5] [] [] t119231 = true := by
  decide +kernel
def t119230 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119230_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,0,3,0,5] [10] [] t119230 = true := by
  decide +kernel
def t119229 : CertTree := (.branch false t156395 [(3,t156396),(6,t156397)])
theorem t119229_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,0,3,10,5] [] [] t119229 = true := by
  dsimp only [t119229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156395_ok,t156396_ok,t156397_ok]
  decide +kernel
def t119228 : CertTree := (.conflictDup 1 3 4 7)
theorem t119228_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,10,3,0,5] [] [] t119228 = true := by
  decide +kernel
def t119227 : CertTree := (.conflictDup 1 3 3 6)
theorem t119227_ok : checkTreeNode 11 72 11 [1,7,9,10,4,2,0,3,0,5] [] [] t119227 = true := by
  decide +kernel
def t119226 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t119226_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,0,3,0,5] [10] [] t119226 = true := by
  decide +kernel
def t119225 : CertTree := (.conflictDup 5 7 8 10)
theorem t119225_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,10,3,5,7] [] [] t119225 = true := by
  decide +kernel
def t119224 : CertTree := (.dual 9998 [(714,p 0x54a39851ca20e41a3082),(1429,p 0xa1082)] [])
theorem t119224_ok : checkTreeNode 11 72 11 [1,0,9,10,4,2,0,3,5,7] [] [] t119224 = true := by
  decide +kernel
def t119223 : CertTree := (.advance 0 2 t156394)
theorem t119223_ok : checkTreeNode 11 72 11 [1,10,9,0,4,2,0,3,5,7] [] [] t119223 = true := by
  dsimp only [t119223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156394_ok]
  decide +kernel
def t119222 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119222_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,0,3,5,7] [10] [] t119222 = true := by
  decide +kernel
def t119221 : CertTree := (.branch false t156390 [(2,t156391),(3,t156392),(6,t156393)])
theorem t119221_ok : checkTreeNode 11 72 11 [1,9,0,0,4,2,0,3,5,7] [] [] t119221 = true := by
  dsimp only [t119221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156390_ok,t156391_ok,t156392_ok,t156393_ok]
  decide +kernel
def t80828 : CertTree := (.advance 4 6 t119274)
theorem t80828_ok : checkTreeNode 11 72 10 [1,0,0,6,8,2,0,3,4,5] [] [] t80828 = true := by
  dsimp only [t80828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119274_ok]
  decide +kernel
def t80827 : CertTree := (.branch false t119270 [(1,t119271),(4,t119272),(6,t119273)])
theorem t80827_ok : checkTreeNode 11 72 10 [1,0,8,6,0,2,0,3,4,5] [] [] t80827 = true := by
  dsimp only [t80827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119270_ok,t119271_ok,t119272_ok,t119273_ok]
  decide +kernel
def t80826 : CertTree := (.advance 4 6 t119269)
theorem t80826_ok : checkTreeNode 11 72 10 [1,0,6,0,8,2,0,3,4,5] [] [] t80826 = true := by
  dsimp only [t80826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119269_ok]
  decide +kernel
def t80825 : CertTree := (.branch false t119265 [(1,t119266),(4,t119267),(6,t119268)])
theorem t80825_ok : checkTreeNode 11 72 10 [1,0,6,8,0,2,0,3,4,5] [] [] t80825 = true := by
  dsimp only [t80825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119265_ok,t119266_ok,t119267_ok,t119268_ok]
  decide +kernel
def t80824 : CertTree := (.advance 8 10 t119264)
theorem t80824_ok : checkTreeNode 11 72 10 [1,8,0,5,0,2,0,3,4,6] [] [] t80824 = true := by
  dsimp only [t80824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119264_ok]
  decide +kernel
def t80823 : CertTree := (.conflictDup 6 8 8 10)
theorem t80823_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,9,3,4,8] [] [] t80823 = true := by
  decide +kernel
def t80822 : CertTree := (.branch false t119260 [(2,t119261),(3,t119262),(6,t119263)])
theorem t80822_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,0,3,4,8] [] [] t80822 = true := by
  dsimp only [t80822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119260_ok,t119261_ok,t119262_ok,t119263_ok]
  decide +kernel
def t80821 : CertTree := (.branch false t119256 [(2,t119257),(4,t119258),(6,t119259)])
theorem t80821_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,0,3,4,8] [] [] t80821 = true := by
  dsimp only [t80821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119256_ok,t119257_ok,t119258_ok,t119259_ok]
  decide +kernel
def t80820 : CertTree := (.conflictDup 0 3 7 10)
theorem t80820_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,0,3,4,8] [] [] t80820 = true := by
  decide +kernel
def t80819 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t80819_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,0,3,4,8] [9] [] t80819 = true := by
  decide +kernel
def t80818 : CertTree := (.advance 4 6 t119255)
theorem t80818_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,3,4,9] [] [] t80818 = true := by
  dsimp only [t80818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119255_ok]
  decide +kernel
def t80817 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t80817_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,9,3,4,0] [] [] t80817 = true := by
  decide +kernel
def t80816 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t80816_ok : checkTreeNode 11 72 10 [1,5,0,9,8,2,0,3,4,0] [] [] t80816 = true := by
  decide +kernel
def t80815 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t80815_ok : checkTreeNode 11 72 10 [1,5,9,0,8,2,0,3,4,0] [] [] t80815 = true := by
  decide +kernel
def t80814 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t80814_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,3,4,0] [9] [] t80814 = true := by
  decide +kernel
def t80813 : CertTree := (.branch false t119251 [(2,t119252),(4,t119253),(6,t119254)])
theorem t80813_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,3,4,9] [] [] t80813 = true := by
  dsimp only [t80813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119251_ok,t119252_ok,t119253_ok,t119254_ok]
  decide +kernel
def t80812 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t80812_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,3,4,0] [] [] t80812 = true := by
  decide +kernel
def t80811 : CertTree := (.branch false t119247 [(2,t119248),(6,t119249),(9,t119250)])
theorem t80811_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,3,4,0] [] [] t80811 = true := by
  dsimp only [t80811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119247_ok,t119248_ok,t119249_ok,t119250_ok]
  decide +kernel
def t80810 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t80810_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,3,4,0] [] [] t80810 = true := by
  decide +kernel
def t80809 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t80809_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,3,4,0] [9] [] t80809 = true := by
  decide +kernel
def t80808 : CertTree := (.conflictDup 1 3 8 10)
theorem t80808_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,3,4,9] [] [] t80808 = true := by
  decide +kernel
def t80807 : CertTree := (.conflictDup 0 3 5 8)
theorem t80807_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,9,3,4,0] [] [] t80807 = true := by
  decide +kernel
def t80806 : CertTree := (.branch false t119243 [(3,t119244),(6,t119245),(9,t119246)])
theorem t80806_ok : checkTreeNode 11 72 10 [1,5,8,0,9,2,0,3,4,0] [] [] t80806 = true := by
  dsimp only [t80806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119243_ok,t119244_ok,t119245_ok,t119246_ok]
  decide +kernel
def t80805 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t80805_ok : checkTreeNode 11 72 10 [1,5,8,9,0,2,0,3,4,0] [] [] t80805 = true := by
  decide +kernel
def t80804 : CertTree := (.dual 30 [(1,p 0x15294914a41528e62278c41852082902),(2,p 0x15294914a41520e61e68a41842082102),(2,p 0x15294914a40f1ce61a2908),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t80804_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,3,4,0] [9] [] t80804 = true := by
  decide +kernel
def t80803 : CertTree := (.conflictDup 6 8 8 10)
theorem t80803_ok : checkTreeNode 11 72 10 [1,0,8,0,4,2,9,3,7,5] [] [] t80803 = true := by
  decide +kernel
def t80802 : CertTree := (.conflictDup 3 6 7 10)
theorem t80802_ok : checkTreeNode 11 72 10 [1,0,8,9,4,2,0,3,7,5] [] [] t80802 = true := by
  decide +kernel
def t80801 : CertTree := (.conflictDup 0 2 7 9)
theorem t80801_ok : checkTreeNode 11 72 10 [1,9,8,0,4,2,0,3,7,5] [] [] t80801 = true := by
  decide +kernel
def t80800 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80800_ok : checkTreeNode 11 72 10 [1,0,8,0,4,2,0,3,7,5] [9] [] t80800 = true := by
  decide +kernel
def t80799 : CertTree := (.advance 7 9 t119242)
theorem t80799_ok : checkTreeNode 11 72 10 [1,8,0,0,4,2,0,3,7,5] [] [] t80799 = true := by
  dsimp only [t80799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119242_ok]
  decide +kernel
def t80798 : CertTree := (.conflictDup 5 7 7 9)
theorem t80798_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,9,3,8,5] [] [] t80798 = true := by
  decide +kernel
def t80797 : CertTree := (.conflictDup 3 5 8 10)
theorem t80797_ok : checkTreeNode 11 72 10 [1,0,7,9,4,2,0,3,8,5] [] [] t80797 = true := by
  decide +kernel
def t80796 : CertTree := (.conflictDup 1 3 7 10)
theorem t80796_ok : checkTreeNode 11 72 10 [1,9,7,0,4,2,0,3,8,5] [] [] t80796 = true := by
  decide +kernel
def t80795 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80795_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,3,8,5] [9] [] t80795 = true := by
  decide +kernel
def t80794 : CertTree := (.branch false t119238 [(3,t119239),(6,t119240),(8,t119241)])
theorem t80794_ok : checkTreeNode 11 72 10 [1,8,7,0,4,2,0,3,0,5] [] [] t80794 = true := by
  dsimp only [t80794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119238_ok,t119239_ok,t119240_ok,t119241_ok]
  decide +kernel
def t80793 : CertTree := (.branch false t119234 [(2,t119235),(3,t119236),(6,t119237)])
theorem t80793_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,0,3,9,5] [] [] t80793 = true := by
  dsimp only [t80793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119234_ok,t119235_ok,t119236_ok,t119237_ok]
  decide +kernel
def t80792 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t80792_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,9,3,0,5] [] [] t80792 = true := by
  decide +kernel
def t80791 : CertTree := (.branch false t119230 [(2,t119231),(6,t119232),(8,t119233)])
theorem t80791_ok : checkTreeNode 11 72 10 [1,7,0,9,4,2,0,3,0,5] [] [] t80791 = true := by
  dsimp only [t80791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119230_ok,t119231_ok,t119232_ok,t119233_ok]
  decide +kernel
def t80790 : CertTree := (.branch false t119226 [(3,t119227),(6,t119228),(8,t119229)])
theorem t80790_ok : checkTreeNode 11 72 10 [1,7,9,0,4,2,0,3,0,5] [] [] t80790 = true := by
  dsimp only [t80790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119226_ok,t119227_ok,t119228_ok,t119229_ok]
  decide +kernel
def t80789 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t80789_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,0,3,0,5] [9] [] t80789 = true := by
  decide +kernel
def t80788 : CertTree := (.conflictDup 6 8 8 10)
theorem t80788_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,9,3,5,7] [] [] t80788 = true := by
  decide +kernel
def t80787 : CertTree := (.conflictDup 3 6 7 10)
theorem t80787_ok : checkTreeNode 11 72 10 [1,0,0,9,4,2,0,3,5,7] [] [] t80787 = true := by
  decide +kernel
def t80786 : CertTree := (.branch false t119222 [(1,t119223),(3,t119224),(6,t119225)])
theorem t80786_ok : checkTreeNode 11 72 10 [1,0,9,0,4,2,0,3,5,7] [] [] t80786 = true := by
  dsimp only [t80786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119222_ok,t119223_ok,t119224_ok,t119225_ok]
  decide +kernel
def t80785 : CertTree := (.advance 0 2 t119221)
theorem t80785_ok : checkTreeNode 11 72 10 [1,9,0,0,4,2,0,3,5,7] [] [] t80785 = true := by
  dsimp only [t80785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119221_ok]
  decide +kernel
def t80784 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t80784_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,0,3,5,7] [9] [] t80784 = true := by
  decide +kernel
def t80783 : CertTree := (.conflictDup 4 7 8 10)
theorem t80783_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,9,3,8,7] [] [] t80783 = true := by
  decide +kernel
def t80782 : CertTree := (.conflictDup 3 6 8 10)
theorem t80782_ok : checkTreeNode 11 72 10 [1,0,5,9,4,2,0,3,8,7] [] [] t80782 = true := by
  decide +kernel
def t80781 : CertTree := (.conflictDup 0 3 8 10)
theorem t80781_ok : checkTreeNode 11 72 10 [1,9,5,0,4,2,0,3,8,7] [] [] t80781 = true := by
  decide +kernel
def t80780 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80780_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,0,3,8,7] [9] [] t80780 = true := by
  decide +kernel
def t47134 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t47134_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,8,3,4,5] [] [] t47134 = true := by
  decide +kernel
def t47133 : CertTree := (.advance 8 10 t80828)
theorem t47133_ok : checkTreeNode 11 72 9 [1,0,0,6,8,2,0,3,4,5] [] [] t47133 = true := by
  dsimp only [t47133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80828_ok]
  decide +kernel
def t47132 : CertTree := (.advance 8 10 t80827)
theorem t47132_ok : checkTreeNode 11 72 9 [1,0,8,6,0,2,0,3,4,5] [] [] t47132 = true := by
  dsimp only [t47132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80827_ok]
  decide +kernel
def t47131 : CertTree := (.conflictDup 0 2 8 10)
theorem t47131_ok : checkTreeNode 11 72 9 [1,8,0,6,0,2,0,3,4,5] [] [] t47131 = true := by
  decide +kernel
def t47130 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47130_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,0,3,4,5] [8] [] t47130 = true := by
  decide +kernel
def t47129 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47129_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,8,3,4,5] [] [] t47129 = true := by
  decide +kernel
def t47128 : CertTree := (.advance 8 10 t80826)
theorem t47128_ok : checkTreeNode 11 72 9 [1,0,6,0,8,2,0,3,4,5] [] [] t47128 = true := by
  dsimp only [t47128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80826_ok]
  decide +kernel
def t47127 : CertTree := (.advance 8 10 t80825)
theorem t47127_ok : checkTreeNode 11 72 9 [1,0,6,8,0,2,0,3,4,5] [] [] t47127 = true := by
  dsimp only [t47127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80825_ok]
  decide +kernel
def t47126 : CertTree := (.conflictDup 0 2 8 10)
theorem t47126_ok : checkTreeNode 11 72 9 [1,8,6,0,0,2,0,3,4,5] [] [] t47126 = true := by
  decide +kernel
def t47125 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t47125_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,0,3,4,5] [8] [] t47125 = true := by
  decide +kernel
def t47124 : CertTree := (.conflictDup 5 7 8 10)
theorem t47124_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,8,3,4,6] [] [] t47124 = true := by
  decide +kernel
def t47123 : CertTree := (.conflictDup 4 6 8 10)
theorem t47123_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,0,3,4,6] [] [] t47123 = true := by
  decide +kernel
def t47122 : CertTree := (.conflictDup 2 4 7 10)
theorem t47122_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,0,3,4,6] [] [] t47122 = true := by
  decide +kernel
def t47121 : CertTree := (.advance 0 2 t80824)
theorem t47121_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,0,3,4,6] [] [] t47121 = true := by
  dsimp only [t47121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80824_ok]
  decide +kernel
def t47120 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47120_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,0,3,4,6] [8] [] t47120 = true := by
  decide +kernel
def t47119 : CertTree := (.conflictDup 5 7 8 10)
theorem t47119_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,8,3,4,6] [] [] t47119 = true := by
  decide +kernel
def t47118 : CertTree := (.conflictDup 4 6 8 10)
theorem t47118_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,0,3,4,6] [] [] t47118 = true := by
  decide +kernel
def t47117 : CertTree := (.conflictDup 2 4 7 10)
theorem t47117_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,0,3,4,6] [] [] t47117 = true := by
  decide +kernel
def t47116 : CertTree := (.conflictDup 1 3 7 10)
theorem t47116_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,0,3,4,6] [] [] t47116 = true := by
  decide +kernel
def t47115 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t47115_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,0,3,4,6] [8] [] t47115 = true := by
  decide +kernel
def t47114 : CertTree := (.branch false t80819 [(2,t80820),(3,t80821),(4,t80822),(6,t80823)])
theorem t47114_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,3,4,8] [] [] t47114 = true := by
  dsimp only [t47114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80819_ok,t80820_ok,t80821_ok,t80822_ok,t80823_ok]
  decide +kernel
def t47113 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t47113_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,3,4,0] [] [] t47113 = true := by
  decide +kernel
def t47112 : CertTree := (.branch false t80814 [(2,t80815),(3,t80816),(6,t80817),(9,t80818)])
theorem t47112_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,3,4,0] [] [] t47112 = true := by
  dsimp only [t47112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80814_ok,t80815_ok,t80816_ok,t80817_ok,t80818_ok]
  decide +kernel
def t47111 : CertTree := (.branch false t80809 [(2,t80810),(4,t80811),(6,t80812),(9,t80813)])
theorem t47111_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,3,4,0] [] [] t47111 = true := by
  dsimp only [t47111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80809_ok,t80810_ok,t80811_ok,t80812_ok,t80813_ok]
  decide +kernel
def t47110 : CertTree := (.branch false t80804 [(3,t80805),(4,t80806),(6,t80807),(9,t80808)])
theorem t47110_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,3,4,0] [] [] t47110 = true := by
  dsimp only [t47110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80804_ok,t80805_ok,t80806_ok,t80807_ok,t80808_ok]
  decide +kernel
def t47109 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t47109_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,3,4,0] [8] [] t47109 = true := by
  decide +kernel
def t47108 : CertTree := (.conflictDup 5 7 7 9)
theorem t47108_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,8,3,7,5] [] [] t47108 = true := by
  decide +kernel
def t47107 : CertTree := (.conflictDup 3 5 8 10)
theorem t47107_ok : checkTreeNode 11 72 9 [1,0,0,8,4,2,0,3,7,5] [] [] t47107 = true := by
  decide +kernel
def t47106 : CertTree := (.branch false t80800 [(1,t80801),(3,t80802),(6,t80803)])
theorem t47106_ok : checkTreeNode 11 72 9 [1,0,8,0,4,2,0,3,7,5] [] [] t47106 = true := by
  dsimp only [t47106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80800_ok,t80801_ok,t80802_ok,t80803_ok]
  decide +kernel
def t47105 : CertTree := (.advance 0 2 t80799)
theorem t47105_ok : checkTreeNode 11 72 9 [1,8,0,0,4,2,0,3,7,5] [] [] t47105 = true := by
  dsimp only [t47105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80799_ok]
  decide +kernel
def t47104 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t47104_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,3,7,5] [8] [] t47104 = true := by
  decide +kernel
def t47103 : CertTree := (.branch false t80795 [(1,t80796),(3,t80797),(6,t80798)])
theorem t47103_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,3,8,5] [] [] t47103 = true := by
  dsimp only [t47103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80795_ok,t80796_ok,t80797_ok,t80798_ok]
  decide +kernel
def t47102 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t47102_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,8,3,0,5] [] [] t47102 = true := by
  decide +kernel
def t47101 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t47101_ok : checkTreeNode 11 72 9 [1,0,7,8,4,2,0,3,0,5] [] [] t47101 = true := by
  decide +kernel
def t47100 : CertTree := (.advance 0 2 t80794)
theorem t47100_ok : checkTreeNode 11 72 9 [1,8,7,0,4,2,0,3,0,5] [] [] t47100 = true := by
  dsimp only [t47100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80794_ok]
  decide +kernel
def t47099 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t47099_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,3,0,5] [8] [] t47099 = true := by
  decide +kernel
def t47098 : CertTree := (.branch false t80789 [(2,t80790),(3,t80791),(6,t80792),(8,t80793)])
theorem t47098_ok : checkTreeNode 11 72 9 [1,7,0,0,4,2,0,3,0,5] [] [] t47098 = true := by
  dsimp only [t47098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80789_ok,t80790_ok,t80791_ok,t80792_ok,t80793_ok]
  decide +kernel
def t47097 : CertTree := (.branch false t80784 [(1,t80785),(2,t80786),(3,t80787),(6,t80788)])
theorem t47097_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,3,5,7] [] [] t47097 = true := by
  dsimp only [t47097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80784_ok,t80785_ok,t80786_ok,t80787_ok,t80788_ok]
  decide +kernel
def t47096 : CertTree := (.branch false t80780 [(1,t80781),(3,t80782),(6,t80783)])
theorem t47096_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,3,8,7] [] [] t47096 = true := by
  dsimp only [t47096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80780_ok,t80781_ok,t80782_ok,t80783_ok]
  decide +kernel
def t47095 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t47095_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,8,3,0,7] [] [] t47095 = true := by
  decide +kernel
def t47094 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t47094_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,0,3,0,7] [] [] t47094 = true := by
  decide +kernel
def t47093 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t47093_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,0,3,0,7] [] [] t47093 = true := by
  decide +kernel
def t47092 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t47092_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,3,0,7] [8] [] t47092 = true := by
  decide +kernel
def t23586 : CertTree := (.branch false t47130 [(1,t47131),(2,t47132),(4,t47133),(6,t47134)])
theorem t23586_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,3,4,5] [] [] t23586 = true := by
  dsimp only [t23586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47130_ok,t47131_ok,t47132_ok,t47133_ok,t47134_ok]
  decide +kernel
def t23585 : CertTree := (.branch false t47125 [(1,t47126),(3,t47127),(4,t47128),(6,t47129)])
theorem t23585_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,3,4,5] [] [] t23585 = true := by
  dsimp only [t23585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47125_ok,t47126_ok,t47127_ok,t47128_ok,t47129_ok]
  decide +kernel
def t23584 : CertTree := (.branch false t47120 [(1,t47121),(2,t47122),(4,t47123),(6,t47124)])
theorem t23584_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,3,4,6] [] [] t23584 = true := by
  dsimp only [t23584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47120_ok,t47121_ok,t47122_ok,t47123_ok,t47124_ok]
  decide +kernel
def t23583 : CertTree := (.branch false t47115 [(1,t47116),(3,t47117),(4,t47118),(6,t47119)])
theorem t23583_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,3,4,6] [] [] t23583 = true := by
  dsimp only [t23583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47115_ok,t47116_ok,t47117_ok,t47118_ok,t47119_ok]
  decide +kernel
def t23582 : CertTree := (.branch false t47109 [(2,t47110),(3,t47111),(4,t47112),(6,t47113),(9,t47114)])
theorem t23582_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,3,4,0] [] [] t23582 = true := by
  dsimp only [t23582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47109_ok,t47110_ok,t47111_ok,t47112_ok,t47113_ok,t47114_ok]
  decide +kernel
def t23581 : CertTree := (.branch false t47104 [(1,t47105),(2,t47106),(3,t47107),(6,t47108)])
theorem t23581_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,3,7,5] [] [] t23581 = true := by
  dsimp only [t23581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47104_ok,t47105_ok,t47106_ok,t47107_ok,t47108_ok]
  decide +kernel
def t23580 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t23580_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,3,0,5] [] [] t23580 = true := by
  decide +kernel
def t23579 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t23579_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,3,0,5] [] [] t23579 = true := by
  decide +kernel
def t23578 : CertTree := (.branch false t47099 [(1,t47100),(3,t47101),(6,t47102),(8,t47103)])
theorem t23578_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,3,0,5] [] [] t23578 = true := by
  dsimp only [t23578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47099_ok,t47100_ok,t47101_ok,t47102_ok,t47103_ok]
  decide +kernel
def t23577 : CertTree := (.advance 0 2 t47098)
theorem t23577_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,3,0,5] [] [] t23577 = true := by
  dsimp only [t23577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47098_ok]
  decide +kernel
def t23576 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23576_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,3,0,5] [7] [] t23576 = true := by
  decide +kernel
def t23575 : CertTree := (.advance 7 9 t47097)
theorem t23575_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,3,5,7] [] [] t23575 = true := by
  dsimp only [t23575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47097_ok]
  decide +kernel
def t23574 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t23574_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,3,5,0] [] [] t23574 = true := by
  decide +kernel
def t23573 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728739069a3082),(555,p 0xa94a48a52078e730739438e1882),(556,p 0x54a52452903c739838e1882),(3333,p 0x5294)] [])
theorem t23573_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,3,5,0] [] [] t23573 = true := by
  decide +kernel
def t23572 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23572_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,3,5,0] [] [] t23572 = true := by
  decide +kernel
def t23571 : CertTree := (.conflictDup 0 2 7 9)
theorem t23571_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,3,5,0] [] [] t23571 = true := by
  decide +kernel
def t23570 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23570_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,3,5,0] [7] [] t23570 = true := by
  decide +kernel
def t23569 : CertTree := (.branch false t47092 [(1,t47093),(3,t47094),(6,t47095),(8,t47096)])
theorem t23569_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,3,0,7] [] [] t23569 = true := by
  dsimp only [t23569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47092_ok,t47093_ok,t47094_ok,t47095_ok,t47096_ok]
  decide +kernel
def t23568 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23568_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,3,7,0] [] [] t23568 = true := by
  decide +kernel
def t23567 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t23567_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,7,3,0,0] [] [] t23567 = true := by
  decide +kernel
def t23566 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t23566_ok : checkTreeNode 11 72 8 [1,0,5,7,4,2,0,3,0,0] [] [] t23566 = true := by
  decide +kernel
def t23565 : CertTree := (.dual 9999 [(588,p 0x1554a4a0a94730939478c41862083102),(588,p 0x55529282241cc1ce51a2106),(1177,p 0xaa64a50),(4118,p 0x5294)] [])
theorem t23565_ok : checkTreeNode 11 72 8 [1,7,5,0,4,2,0,3,0,0] [] [] t23565 = true := by
  decide +kernel
def t23564 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t23564_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,3,0,0] [7] [] t23564 = true := by
  decide +kernel
def t9217 : CertTree := (.conflictDup 6 8 8 10)
theorem t9217_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,3,4,5] [] [] t9217 = true := by
  decide +kernel
def t9216 : CertTree := (.dual 10000 [(909,p 0x2a51cc24e51a68e1882),(1818,p 0x1238a1082),(2728,p 0x48e1084)] [])
theorem t9216_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,3,4,5] [] [] t9216 = true := by
  decide +kernel
def t9215 : CertTree := (.advance 7 9 t23586)
theorem t9215_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,3,4,5] [] [] t9215 = true := by
  dsimp only [t9215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23586_ok]
  decide +kernel
def t9214 : CertTree := (.advance 7 9 t23585)
theorem t9214_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,3,4,5] [] [] t9214 = true := by
  dsimp only [t9214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23585_ok]
  decide +kernel
def t9213 : CertTree := (.conflictDup 0 2 7 9)
theorem t9213_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,3,4,5] [] [] t9213 = true := by
  decide +kernel
def t9212 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9212_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,3,4,5] [6] [] t9212 = true := by
  decide +kernel
def t9211 : CertTree := (.advance 7 9 t23584)
theorem t9211_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,3,4,6] [] [] t9211 = true := by
  dsimp only [t9211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23584_ok]
  decide +kernel
def t9210 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9210_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,3,4,0] [] [] t9210 = true := by
  decide +kernel
def t9209 : CertTree := (.dual 9998 [(714,p 0x15294914a41528e614728839069a3082),(1429,p 0xa52838a1082)] [])
theorem t9209_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,3,4,0] [] [] t9209 = true := by
  decide +kernel
def t9208 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9208_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,3,4,0] [] [] t9208 = true := by
  decide +kernel
def t9207 : CertTree := (.conflictDup 0 2 7 9)
theorem t9207_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,3,4,0] [] [] t9207 = true := by
  decide +kernel
def t9206 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9206_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,3,4,0] [6] [] t9206 = true := by
  decide +kernel
def t9205 : CertTree := (.advance 7 9 t23583)
theorem t9205_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,3,4,6] [] [] t9205 = true := by
  dsimp only [t9205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23583_ok]
  decide +kernel
def t9204 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9204_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,3,4,0] [] [] t9204 = true := by
  decide +kernel
def t9203 : CertTree := (.dual 8 [(1,p 0x15294914a41324e610728d1883122082),(1,p 0x294a0a1082),(4,p 0x5294)] [])
theorem t9203_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,3,4,0] [] [] t9203 = true := by
  decide +kernel
def t9202 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9202_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,3,4,0] [] [] t9202 = true := by
  decide +kernel
def t9201 : CertTree := (.conflictDup 0 2 7 9)
theorem t9201_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,3,4,0] [] [] t9201 = true := by
  decide +kernel
def t9200 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t9200_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,3,4,0] [6] [] t9200 = true := by
  decide +kernel
def t9199 : CertTree := (.advance 7 9 t23582)
theorem t9199_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,3,4,0] [] [] t9199 = true := by
  dsimp only [t9199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23582_ok]
  decide +kernel
def t9198 : CertTree := (.branch false t23576 [(1,t23577),(2,t23578),(3,t23579),(6,t23580),(8,t23581)])
theorem t9198_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,3,0,5] [] [] t9198 = true := by
  dsimp only [t9198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23576_ok,t23577_ok,t23578_ok,t23579_ok,t23580_ok,t23581_ok]
  decide +kernel
def t9197 : CertTree := (.branch false t23570 [(1,t23571),(2,t23572),(3,t23573),(6,t23574),(9,t23575)])
theorem t9197_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,3,5,0] [] [] t9197 = true := by
  dsimp only [t9197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23570_ok,t23571_ok,t23572_ok,t23573_ok,t23574_ok,t23575_ok]
  decide +kernel
def t9196 : CertTree := (.branch false t23564 [(1,t23565),(3,t23566),(6,t23567),(8,t23568),(9,t23569)])
theorem t9196_ok : checkTreeNode 11 72 7 [1,0,5,0,4,2,0,3,0,0] [] [] t9196 = true := by
  dsimp only [t9196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23564_ok,t23565_ok,t23566_ok,t23567_ok,t23568_ok,t23569_ok]
  decide +kernel
def t2805 : CertTree := (.branch false t9212 [(1,t9213),(2,t9214),(3,t9215),(4,t9216),(6,t9217)])
theorem t2805_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,3,4,5] [] [] t2805 = true := by
  dsimp only [t2805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9212_ok,t9213_ok,t9214_ok,t9215_ok,t9216_ok,t9217_ok]
  decide +kernel
def t2804 : CertTree := (.conflictDup 5 7 7 9)
theorem t2804_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,3,4,0] [] [] t2804 = true := by
  decide +kernel
def t2803 : CertTree := (.conflictDup 4 6 7 9)
theorem t2803_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,3,4,0] [] [] t2803 = true := by
  decide +kernel
def t2802 : CertTree := (.branch false t9206 [(1,t9207),(2,t9208),(4,t9209),(6,t9210),(9,t9211)])
theorem t2802_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,3,4,0] [] [] t2802 = true := by
  dsimp only [t2802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9206_ok,t9207_ok,t9208_ok,t9209_ok,t9210_ok,t9211_ok]
  decide +kernel
def t2801 : CertTree := (.branch false t9200 [(1,t9201),(3,t9202),(4,t9203),(6,t9204),(9,t9205)])
theorem t2801_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,3,4,0] [] [] t2801 = true := by
  dsimp only [t2801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9200_ok,t9201_ok,t9202_ok,t9203_ok,t9204_ok,t9205_ok]
  decide +kernel
def t2800 : CertTree := (.advance 0 2 t9199)
theorem t2800_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,3,4,0] [] [] t2800 = true := by
  dsimp only [t2800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9199_ok]
  decide +kernel
def t2799 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2799_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,3,4,0] [5] [] t2799 = true := by
  decide +kernel
def t2798 : CertTree := (.advance 4 6 t9198)
theorem t2798_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,3,0,5] [] [] t2798 = true := by
  dsimp only [t2798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9198_ok]
  decide +kernel
def t2797 : CertTree := (.advance 4 6 t9197)
theorem t2797_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,3,5,0] [] [] t2797 = true := by
  dsimp only [t2797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9197_ok]
  decide +kernel
def t2796 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t2796_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,5,3,0,0] [] [] t2796 = true := by
  decide +kernel
def t2795 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2795_ok : checkTreeNode 11 72 6 [1,0,0,5,4,2,0,3,0,0] [] [] t2795 = true := by
  decide +kernel
def t2794 : CertTree := (.advance 4 6 t9196)
theorem t2794_ok : checkTreeNode 11 72 6 [1,0,5,0,4,2,0,3,0,0] [] [] t2794 = true := by
  dsimp only [t2794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9196_ok]
  decide +kernel
def t2793 : CertTree := (.conflictDup 0 2 4 6)
theorem t2793_ok : checkTreeNode 11 72 6 [1,5,0,0,4,2,0,3,0,0] [] [] t2793 = true := by
  decide +kernel
def t2792 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2792_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,3,0,0] [5] [] t2792 = true := by
  decide +kernel
def t603 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e6962882),(2,p 0xa94a49554839879a5922082),(2,p 0xa94a4953c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t603_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,0,0,3,0] [4] [] t603 = true := by
  decide +kernel
def t601 : CertTree := (.branch false t2799 [(1,t2800),(2,t2801),(3,t2802),(4,t2803),(6,t2804),(9,t2805)])
theorem t601_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,0,3,4,0] [] [] t601 = true := by
  dsimp only [t601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2799_ok,t2800_ok,t2801_ok,t2802_ok,t2803_ok,t2804_ok,t2805_ok]
  decide +kernel
def t600 : CertTree := (.dual 10000 [(227,p 0x555292814938a4988a26962882),(455,p 0x555292814938a4988a24922082),(227,p 0x555292814938a49889e4922082),(341,p 0x555292814938a49889a48e1882),(682,p 0x294a1238e1882)] [])
theorem t600_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,4,3,0,0] [] [] t600 = true := by
  decide +kernel
def t599 : CertTree := (.branch false t2792 [(1,t2793),(2,t2794),(3,t2795),(6,t2796),(8,t2797),(9,t2798)])
theorem t599_ok : checkTreeNode 11 72 5 [1,0,0,0,4,2,0,3,0,0] [] [] t599 = true := by
  dsimp only [t599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2792_ok,t2793_ok,t2794_ok,t2795_ok,t2796_ok,t2797_ok,t2798_ok]
  decide +kernel
end Pure11L72
