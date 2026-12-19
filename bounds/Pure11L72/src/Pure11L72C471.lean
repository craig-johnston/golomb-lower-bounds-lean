import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228900 : CertTree := (.conflictDup 1 3 7 10)
theorem t228900_ok : checkTreeNode 11 72 17 [1,9,13,11,3,5,7,16,2,4] [] [] t228900 = true := by
  decide +kernel
def t228899 : CertTree := (.dual 1 [] [])
theorem t228899_ok : checkTreeNode 11 72 17 [1,9,13,11,3,5,7,0,2,4] [16] [] t228899 = true := by
  decide +kernel
def t226576 : CertTree := (.branch false t228899 [(7,t228900)])
theorem t226576_ok : checkTreeNode 11 72 16 [1,9,13,11,3,5,7,0,2,4] [] [] t226576 = true := by
  dsimp only [t226576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228899_ok,t228900_ok]
  decide +kernel
def t222043 : CertTree := (.conflictDup 0 3 7 10)
theorem t222043_ok : checkTreeNode 11 72 15 [1,10,9,13,3,5,7,14,2,4] [] [] t222043 = true := by
  decide +kernel
def t222042 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t222042_ok : checkTreeNode 11 72 15 [1,10,9,13,3,5,7,0,2,4] [14] [] t222042 = true := by
  decide +kernel
def t222041 : CertTree := (.advance 4 7 t226576)
theorem t222041_ok : checkTreeNode 11 72 15 [1,9,13,11,3,5,7,0,2,4] [] [] t222041 = true := by
  dsimp only [t222041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226576_ok]
  decide +kernel
def t211437 : CertTree := (.conflictDup 1 3 7 10)
theorem t211437_ok : checkTreeNode 11 72 14 [1,10,9,0,3,5,7,13,2,4] [] [] t211437 = true := by
  decide +kernel
def t211436 : CertTree := (.branch false t222042 [(7,t222043)])
theorem t211436_ok : checkTreeNode 11 72 14 [1,10,9,13,3,5,7,0,2,4] [] [] t211436 = true := by
  dsimp only [t211436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222042_ok,t222043_ok]
  decide +kernel
def t211435 : CertTree := (.dual 9998 [(714,p 0x15290714830a41478e41862083102),(715,p 0x4a10)] [])
theorem t211435_ok : checkTreeNode 11 72 14 [1,10,9,0,3,5,7,0,2,4] [13] [] t211435 = true := by
  decide +kernel
def t211434 : CertTree := (.conflictDup 3 6 7 10)
theorem t211434_ok : checkTreeNode 11 72 14 [1,9,0,11,3,5,7,13,2,4] [] [] t211434 = true := by
  decide +kernel
def t211433 : CertTree := (.advance 3 5 t222041)
theorem t211433_ok : checkTreeNode 11 72 14 [1,9,13,11,3,5,7,0,2,4] [] [] t211433 = true := by
  dsimp only [t211433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222041_ok]
  decide +kernel
def t211432 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211432_ok : checkTreeNode 11 72 14 [1,9,0,11,3,5,7,0,2,4] [13] [] t211432 = true := by
  decide +kernel
def t211431 : CertTree := (.conflictDup 4 7 7 9)
theorem t211431_ok : checkTreeNode 11 72 14 [1,9,11,0,3,5,7,13,2,4] [] [] t211431 = true := by
  decide +kernel
def t211430 : CertTree := (.conflictDup 0 3 3 6)
theorem t211430_ok : checkTreeNode 11 72 14 [1,9,11,13,3,5,7,0,2,4] [] [] t211430 = true := by
  decide +kernel
def t211429 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211429_ok : checkTreeNode 11 72 14 [1,9,11,0,3,5,7,0,2,4] [13] [] t211429 = true := by
  decide +kernel
def t211428 : CertTree := (.conflictDup 3 6 7 9)
theorem t211428_ok : checkTreeNode 11 72 14 [1,11,0,7,3,5,9,13,2,4] [] [] t211428 = true := by
  decide +kernel
def t211427 : CertTree := (.conflictDup 1 3 3 7)
theorem t211427_ok : checkTreeNode 11 72 14 [1,11,13,7,3,5,9,0,2,4] [] [] t211427 = true := by
  decide +kernel
def t211426 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211426_ok : checkTreeNode 11 72 14 [1,11,0,7,3,5,9,0,2,4] [13] [] t211426 = true := by
  decide +kernel
def t211425 : CertTree := (.conflictDup 2 5 7 10)
theorem t211425_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,0,13,2,4] [] [] t211425 = true := by
  decide +kernel
def t211424 : CertTree := (.conflictDup 0 3 4 7)
theorem t211424_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,13,0,2,4] [] [] t211424 = true := by
  decide +kernel
def t211423 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211423_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,0,0,2,4] [13] [] t211423 = true := by
  decide +kernel
def t211422 : CertTree := (.conflictDup 4 7 7 10)
theorem t211422_ok : checkTreeNode 11 72 14 [1,10,0,5,3,9,7,13,2,4] [] [] t211422 = true := by
  decide +kernel
def t211421 : CertTree := (.conflictDup 0 3 3 7)
theorem t211421_ok : checkTreeNode 11 72 14 [1,10,13,5,3,9,7,0,2,4] [] [] t211421 = true := by
  decide +kernel
def t211420 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211420_ok : checkTreeNode 11 72 14 [1,10,0,5,3,9,7,0,2,4] [13] [] t211420 = true := by
  decide +kernel
def t211419 : CertTree := (.conflictDup 4 7 7 10)
theorem t211419_ok : checkTreeNode 11 72 14 [1,11,0,5,3,7,9,13,2,4] [] [] t211419 = true := by
  decide +kernel
def t211418 : CertTree := (.conflictDup 1 3 3 7)
theorem t211418_ok : checkTreeNode 11 72 14 [1,11,13,5,3,7,9,0,2,4] [] [] t211418 = true := by
  decide +kernel
def t211417 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211417_ok : checkTreeNode 11 72 14 [1,11,0,5,3,7,9,0,2,4] [13] [] t211417 = true := by
  decide +kernel
def t211416 : CertTree := (.conflictDup 3 6 7 9)
theorem t211416_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,0,13,2,4] [] [] t211416 = true := by
  decide +kernel
def t211415 : CertTree := (.conflictDup 1 3 5 7)
theorem t211415_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,13,0,2,4] [] [] t211415 = true := by
  decide +kernel
def t211414 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211414_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,0,0,2,4] [13] [] t211414 = true := by
  decide +kernel
def t190619 : CertTree := (.conflictDup 2 4 6 9)
theorem t190619_ok : checkTreeNode 11 72 13 [1,0,10,11,3,5,12,7,2,4] [] [] t190619 = true := by
  decide +kernel
def t190618 : CertTree := (.conflictDup 0 2 7 10)
theorem t190618_ok : checkTreeNode 11 72 13 [1,12,10,11,3,5,0,7,2,4] [] [] t190618 = true := by
  decide +kernel
def t190617 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t190617_ok : checkTreeNode 11 72 13 [1,0,10,11,3,5,0,7,2,4] [12] [] t190617 = true := by
  decide +kernel
def t190616 : CertTree := (.branch false t211435 [(3,t211436),(7,t211437)])
theorem t190616_ok : checkTreeNode 11 72 13 [1,10,9,0,3,5,7,0,2,4] [] [] t190616 = true := by
  dsimp only [t190616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211435_ok,t211436_ok,t211437_ok]
  decide +kernel
def t190615 : CertTree := (.branch false t211432 [(2,t211433),(7,t211434)])
theorem t190615_ok : checkTreeNode 11 72 13 [1,9,0,11,3,5,7,0,2,4] [] [] t190615 = true := by
  dsimp only [t190615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211432_ok,t211433_ok,t211434_ok]
  decide +kernel
def t190614 : CertTree := (.branch false t211429 [(3,t211430),(7,t211431)])
theorem t190614_ok : checkTreeNode 11 72 13 [1,9,11,0,3,5,7,0,2,4] [] [] t190614 = true := by
  dsimp only [t190614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211429_ok,t211430_ok,t211431_ok]
  decide +kernel
def t190613 : CertTree := (.conflictDup 2 4 7 10)
theorem t190613_ok : checkTreeNode 11 72 13 [1,0,11,7,3,5,9,12,2,4] [] [] t190613 = true := by
  decide +kernel
def t190612 : CertTree := (.conflictDup 0 3 3 7)
theorem t190612_ok : checkTreeNode 11 72 13 [1,12,11,7,3,5,9,0,2,4] [] [] t190612 = true := by
  decide +kernel
def t190611 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190611_ok : checkTreeNode 11 72 13 [1,0,11,7,3,5,9,0,2,4] [12] [] t190611 = true := by
  decide +kernel
def t190610 : CertTree := (.branch false t211426 [(2,t211427),(7,t211428)])
theorem t190610_ok : checkTreeNode 11 72 13 [1,11,0,7,3,5,9,0,2,4] [] [] t190610 = true := by
  dsimp only [t190610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211426_ok,t211427_ok,t211428_ok]
  decide +kernel
def t190609 : CertTree := (.conflictDup 5 7 7 10)
theorem t190609_ok : checkTreeNode 11 72 13 [1,0,9,7,3,5,12,11,2,4] [] [] t190609 = true := by
  decide +kernel
def t190608 : CertTree := (.conflictDup 0 2 7 9)
theorem t190608_ok : checkTreeNode 11 72 13 [1,12,9,7,3,5,0,11,2,4] [] [] t190608 = true := by
  decide +kernel
def t190607 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190607_ok : checkTreeNode 11 72 13 [1,0,9,7,3,5,0,11,2,4] [12] [] t190607 = true := by
  decide +kernel
def t190606 : CertTree := (.branch false t211423 [(6,t211424),(7,t211425)])
theorem t190606_ok : checkTreeNode 11 72 13 [1,11,9,7,3,5,0,0,2,4] [] [] t190606 = true := by
  dsimp only [t190606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211423_ok,t211424_ok,t211425_ok]
  decide +kernel
def t190605 : CertTree := (.conflictDup 2 4 5 7)
theorem t190605_ok : checkTreeNode 11 72 13 [1,0,7,10,3,5,12,9,2,4] [] [] t190605 = true := by
  decide +kernel
def t190604 : CertTree := (.conflictDup 0 2 3 5)
theorem t190604_ok : checkTreeNode 11 72 13 [1,12,7,10,3,5,0,9,2,4] [] [] t190604 = true := by
  decide +kernel
def t190603 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190603_ok : checkTreeNode 11 72 13 [1,0,7,10,3,5,0,9,2,4] [12] [] t190603 = true := by
  decide +kernel
def t190602 : CertTree := (.conflictDup 2 4 7 10)
theorem t190602_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,0,12,2,4] [] [] t190602 = true := by
  decide +kernel
def t190601 : CertTree := (.conflictDup 0 3 5 7)
theorem t190601_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,12,0,2,4] [] [] t190601 = true := by
  decide +kernel
def t190600 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t190600_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,0,0,2,4] [12] [] t190600 = true := by
  decide +kernel
def t190599 : CertTree := (.branch false t211420 [(2,t211421),(7,t211422)])
theorem t190599_ok : checkTreeNode 11 72 13 [1,10,0,5,3,9,7,0,2,4] [] [] t190599 = true := by
  dsimp only [t190599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211420_ok,t211421_ok,t211422_ok]
  decide +kernel
def t190598 : CertTree := (.conflictDup 2 4 7 9)
theorem t190598_ok : checkTreeNode 11 72 13 [1,10,9,5,3,0,7,12,2,4] [] [] t190598 = true := by
  decide +kernel
def t190597 : CertTree := (.conflictDup 1 3 5 7)
theorem t190597_ok : checkTreeNode 11 72 13 [1,10,9,5,3,12,7,0,2,4] [] [] t190597 = true := by
  decide +kernel
def t190596 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190596_ok : checkTreeNode 11 72 13 [1,10,9,5,3,0,7,0,2,4] [12] [] t190596 = true := by
  decide +kernel
def t190595 : CertTree := (.conflictDup 3 6 6 9)
theorem t190595_ok : checkTreeNode 11 72 13 [1,9,0,5,3,12,7,11,2,4] [] [] t190595 = true := by
  decide +kernel
def t190594 : CertTree := (.conflictDup 2 4 7 10)
theorem t190594_ok : checkTreeNode 11 72 13 [1,9,12,5,3,0,7,11,2,4] [] [] t190594 = true := by
  decide +kernel
def t190593 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t190593_ok : checkTreeNode 11 72 13 [1,9,0,5,3,0,7,11,2,4] [12] [] t190593 = true := by
  decide +kernel
def t190592 : CertTree := (.conflictDup 5 7 7 10)
theorem t190592_ok : checkTreeNode 11 72 13 [1,9,0,5,3,11,7,12,2,4] [] [] t190592 = true := by
  decide +kernel
def t190591 : CertTree := (.conflictDup 1 3 4 7)
theorem t190591_ok : checkTreeNode 11 72 13 [1,9,12,5,3,11,7,0,2,4] [] [] t190591 = true := by
  decide +kernel
def t190590 : CertTree := (.dual 10004 [(385,p 0x15290714830a4144a083c618828c2),(769,p 0x2a520e2c518818c2)] [])
theorem t190590_ok : checkTreeNode 11 72 13 [1,9,0,5,3,11,7,0,2,4] [12] [] t190590 = true := by
  decide +kernel
def t190589 : CertTree := (.conflictDup 1 4 6 10)
theorem t190589_ok : checkTreeNode 11 72 13 [1,9,11,5,3,0,7,12,2,4] [] [] t190589 = true := by
  decide +kernel
def t190588 : CertTree := (.conflictDup 2 5 5 7)
theorem t190588_ok : checkTreeNode 11 72 13 [1,9,11,5,3,12,7,0,2,4] [] [] t190588 = true := by
  decide +kernel
def t190587 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t190587_ok : checkTreeNode 11 72 13 [1,9,11,5,3,0,7,0,2,4] [12] [] t190587 = true := by
  decide +kernel
def t190586 : CertTree := (.branch false t211417 [(2,t211418),(7,t211419)])
theorem t190586_ok : checkTreeNode 11 72 13 [1,11,0,5,3,7,9,0,2,4] [] [] t190586 = true := by
  dsimp only [t190586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211417_ok,t211418_ok,t211419_ok]
  decide +kernel
def t190585 : CertTree := (.conflictDup 5 7 7 10)
theorem t190585_ok : checkTreeNode 11 72 13 [1,0,9,5,3,7,11,12,2,4] [] [] t190585 = true := by
  decide +kernel
def t190584 : CertTree := (.conflictDup 1 3 4 7)
theorem t190584_ok : checkTreeNode 11 72 13 [1,12,9,5,3,7,11,0,2,4] [] [] t190584 = true := by
  decide +kernel
def t190583 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190583_ok : checkTreeNode 11 72 13 [1,0,9,5,3,7,11,0,2,4] [12] [] t190583 = true := by
  decide +kernel
def t190582 : CertTree := (.branch false t211414 [(6,t211415),(7,t211416)])
theorem t190582_ok : checkTreeNode 11 72 13 [1,11,9,5,3,7,0,0,2,4] [] [] t190582 = true := by
  dsimp only [t190582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211414_ok,t211415_ok,t211416_ok]
  decide +kernel
def t160924 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t160924_ok : checkTreeNode 11 72 12 [1,0,10,0,3,5,11,7,2,4] [] [] t160924 = true := by
  decide +kernel
def t160923 : CertTree := (.branch false t190617 [(1,t190618),(6,t190619)])
theorem t160923_ok : checkTreeNode 11 72 12 [1,0,10,11,3,5,0,7,2,4] [] [] t160923 = true := by
  dsimp only [t160923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190617_ok,t190618_ok,t190619_ok]
  decide +kernel
def t160922 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t160922_ok : checkTreeNode 11 72 12 [1,11,10,0,3,5,0,7,2,4] [] [] t160922 = true := by
  decide +kernel
def t160921 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t160921_ok : checkTreeNode 11 72 12 [1,0,10,0,3,5,0,7,2,4] [11] [] t160921 = true := by
  decide +kernel
def t160920 : CertTree := (.conflictDup 3 5 7 9)
theorem t160920_ok : checkTreeNode 11 72 12 [1,0,9,10,3,5,7,11,2,4] [] [] t160920 = true := by
  decide +kernel
def t160919 : CertTree := (.conflictDup 0 2 5 7)
theorem t160919_ok : checkTreeNode 11 72 12 [1,11,9,10,3,5,7,0,2,4] [] [] t160919 = true := by
  decide +kernel
def t160918 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160918_ok : checkTreeNode 11 72 12 [1,0,9,10,3,5,7,0,2,4] [11] [] t160918 = true := by
  decide +kernel
def t160917 : CertTree := (.advance 5 7 t190616)
theorem t160917_ok : checkTreeNode 11 72 12 [1,10,9,0,3,5,7,0,2,4] [] [] t160917 = true := by
  dsimp only [t160917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190616_ok]
  decide +kernel
def t160916 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t160916_ok : checkTreeNode 11 72 12 [1,9,0,0,3,5,7,11,2,4] [] [] t160916 = true := by
  decide +kernel
def t160915 : CertTree := (.advance 5 7 t190615)
theorem t160915_ok : checkTreeNode 11 72 12 [1,9,0,11,3,5,7,0,2,4] [] [] t160915 = true := by
  dsimp only [t160915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190615_ok]
  decide +kernel
def t160914 : CertTree := (.advance 5 7 t190614)
theorem t160914_ok : checkTreeNode 11 72 12 [1,9,11,0,3,5,7,0,2,4] [] [] t160914 = true := by
  dsimp only [t160914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190614_ok]
  decide +kernel
def t160913 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t160913_ok : checkTreeNode 11 72 12 [1,9,0,0,3,5,7,0,2,4] [11] [] t160913 = true := by
  decide +kernel
def t160912 : CertTree := (.conflictDup 4 7 7 10)
theorem t160912_ok : checkTreeNode 11 72 12 [1,0,0,7,3,5,9,11,2,4] [] [] t160912 = true := by
  decide +kernel
def t160911 : CertTree := (.branch false t190611 [(1,t190612),(7,t190613)])
theorem t160911_ok : checkTreeNode 11 72 12 [1,0,11,7,3,5,9,0,2,4] [] [] t160911 = true := by
  dsimp only [t160911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190611_ok,t190612_ok,t190613_ok]
  decide +kernel
def t160910 : CertTree := (.advance 0 2 t190610)
theorem t160910_ok : checkTreeNode 11 72 12 [1,11,0,7,3,5,9,0,2,4] [] [] t160910 = true := by
  dsimp only [t160910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190610_ok]
  decide +kernel
def t160909 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t160909_ok : checkTreeNode 11 72 12 [1,0,0,7,3,5,9,0,2,4] [11] [] t160909 = true := by
  decide +kernel
def t160908 : CertTree := (.branch false t190607 [(1,t190608),(6,t190609)])
theorem t160908_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,0,11,2,4] [] [] t160908 = true := by
  dsimp only [t160908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190607_ok,t190608_ok,t190609_ok]
  decide +kernel
def t160907 : CertTree := (.conflictDup 2 4 5 7)
theorem t160907_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,11,0,2,4] [] [] t160907 = true := by
  decide +kernel
def t160906 : CertTree := (.advance 0 2 t190606)
theorem t160906_ok : checkTreeNode 11 72 12 [1,11,9,7,3,5,0,0,2,4] [] [] t160906 = true := by
  dsimp only [t160906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190606_ok]
  decide +kernel
def t160905 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160905_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,0,0,2,4] [11] [] t160905 = true := by
  decide +kernel
def t160904 : CertTree := (.branch false t190603 [(1,t190604),(6,t190605)])
theorem t160904_ok : checkTreeNode 11 72 12 [1,0,7,10,3,5,0,9,2,4] [] [] t160904 = true := by
  dsimp only [t160904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190603_ok,t190604_ok,t190605_ok]
  decide +kernel
def t160903 : CertTree := (.conflictDup 2 5 6 9)
theorem t160903_ok : checkTreeNode 11 72 12 [1,0,7,11,3,5,9,10,2,4] [] [] t160903 = true := by
  decide +kernel
def t160902 : CertTree := (.conflictDup 0 2 7 9)
theorem t160902_ok : checkTreeNode 11 72 12 [1,11,7,0,3,5,9,10,2,4] [] [] t160902 = true := by
  decide +kernel
def t160901 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t160901_ok : checkTreeNode 11 72 12 [1,0,7,0,3,5,9,10,2,4] [11] [] t160901 = true := by
  decide +kernel
def t160900 : CertTree := (.conflictDup 3 6 7 10)
theorem t160900_ok : checkTreeNode 11 72 12 [1,0,7,9,3,5,10,11,2,4] [] [] t160900 = true := by
  decide +kernel
def t160899 : CertTree := (.conflictDup 1 3 4 7)
theorem t160899_ok : checkTreeNode 11 72 12 [1,11,7,9,3,5,10,0,2,4] [] [] t160899 = true := by
  decide +kernel
def t160898 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160898_ok : checkTreeNode 11 72 12 [1,0,7,9,3,5,10,0,2,4] [11] [] t160898 = true := by
  decide +kernel
def t160897 : CertTree := (.conflictDup 0 3 7 10)
theorem t160897_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,0,11,2,4] [] [] t160897 = true := by
  decide +kernel
def t160896 : CertTree := (.conflictDup 1 3 5 7)
theorem t160896_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,11,0,2,4] [] [] t160896 = true := by
  decide +kernel
def t160895 : CertTree := (.branch false t190600 [(6,t190601),(7,t190602)])
theorem t160895_ok : checkTreeNode 11 72 12 [1,9,7,11,3,5,0,0,2,4] [] [] t160895 = true := by
  dsimp only [t160895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190600_ok,t190601_ok,t190602_ok]
  decide +kernel
def t160894 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t160894_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,0,0,2,4] [11] [] t160894 = true := by
  decide +kernel
def t160893 : CertTree := (.conflictDup 3 6 6 9)
theorem t160893_ok : checkTreeNode 11 72 12 [1,0,0,5,3,11,10,7,2,4] [] [] t160893 = true := by
  decide +kernel
def t160892 : CertTree := (.conflictDup 2 5 6 9)
theorem t160892_ok : checkTreeNode 11 72 12 [1,0,11,5,3,0,10,7,2,4] [] [] t160892 = true := by
  decide +kernel
def t160891 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t160891_ok : checkTreeNode 11 72 12 [1,11,0,5,3,0,10,7,2,4] [] [] t160891 = true := by
  decide +kernel
def t160890 : CertTree := (.dual 16 [(1,p 0x99262863106962882),(2,p 0x34631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t160890_ok : checkTreeNode 11 72 12 [1,0,0,5,3,0,10,7,2,4] [11] [] t160890 = true := by
  decide +kernel
def t160889 : CertTree := (.conflictDup 2 5 6 8)
theorem t160889_ok : checkTreeNode 11 72 12 [1,0,10,5,3,0,11,7,2,4] [] [] t160889 = true := by
  decide +kernel
def t160888 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t160888_ok : checkTreeNode 11 72 12 [1,0,10,5,3,11,0,7,2,4] [] [] t160888 = true := by
  decide +kernel
def t160887 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t160887_ok : checkTreeNode 11 72 12 [1,11,10,5,3,0,0,7,2,4] [] [] t160887 = true := by
  decide +kernel
def t160886 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t160886_ok : checkTreeNode 11 72 12 [1,0,10,5,3,0,0,7,2,4] [11] [] t160886 = true := by
  decide +kernel
def t160885 : CertTree := (.conflictDup 3 6 7 10)
theorem t160885_ok : checkTreeNode 11 72 12 [1,0,10,5,3,9,7,11,2,4] [] [] t160885 = true := by
  decide +kernel
def t160884 : CertTree := (.conflictDup 0 2 4 6)
theorem t160884_ok : checkTreeNode 11 72 12 [1,11,10,5,3,9,7,0,2,4] [] [] t160884 = true := by
  decide +kernel
def t160883 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160883_ok : checkTreeNode 11 72 12 [1,0,10,5,3,9,7,0,2,4] [11] [] t160883 = true := by
  decide +kernel
def t160882 : CertTree := (.advance 4 6 t190599)
theorem t160882_ok : checkTreeNode 11 72 12 [1,10,0,5,3,9,7,0,2,4] [] [] t160882 = true := by
  dsimp only [t160882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190599_ok]
  decide +kernel
def t160881 : CertTree := (.branch false t190596 [(5,t190597),(7,t190598)])
theorem t160881_ok : checkTreeNode 11 72 12 [1,10,9,5,3,0,7,0,2,4] [] [] t160881 = true := by
  dsimp only [t160881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190596_ok,t190597_ok,t190598_ok]
  decide +kernel
def t160880 : CertTree := (.branch false t190593 [(2,t190594),(5,t190595)])
theorem t160880_ok : checkTreeNode 11 72 12 [1,9,0,5,3,0,7,11,2,4] [] [] t160880 = true := by
  dsimp only [t160880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190593_ok,t190594_ok,t190595_ok]
  decide +kernel
def t160879 : CertTree := (.branch false t190590 [(2,t190591),(7,t190592)])
theorem t160879_ok : checkTreeNode 11 72 12 [1,9,0,5,3,11,7,0,2,4] [] [] t160879 = true := by
  dsimp only [t160879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190590_ok,t190591_ok,t190592_ok]
  decide +kernel
def t160878 : CertTree := (.branch false t190587 [(5,t190588),(7,t190589)])
theorem t160878_ok : checkTreeNode 11 72 12 [1,9,11,5,3,0,7,0,2,4] [] [] t160878 = true := by
  dsimp only [t160878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190587_ok,t190588_ok,t190589_ok]
  decide +kernel
def t160877 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t160877_ok : checkTreeNode 11 72 12 [1,9,0,5,3,0,7,0,2,4] [11] [] t160877 = true := by
  decide +kernel
def t160876 : CertTree := (.dual 2 [(1,p 0x48a1082)] [])
theorem t160876_ok : checkTreeNode 11 72 12 [1,0,0,5,3,7,9,11,2,4] [] [] t160876 = true := by
  decide +kernel
def t160875 : CertTree := (.conflictDup 2 4 5 7)
theorem t160875_ok : checkTreeNode 11 72 12 [1,0,11,5,3,7,9,0,2,4] [] [] t160875 = true := by
  decide +kernel
def t160874 : CertTree := (.advance 0 2 t190586)
theorem t160874_ok : checkTreeNode 11 72 12 [1,11,0,5,3,7,9,0,2,4] [] [] t160874 = true := by
  dsimp only [t160874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190586_ok]
  decide +kernel
def t160873 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t160873_ok : checkTreeNode 11 72 12 [1,0,0,5,3,7,9,0,2,4] [11] [] t160873 = true := by
  decide +kernel
def t160872 : CertTree := (.conflictDup 2 5 7 10)
theorem t160872_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,0,11,2,4] [] [] t160872 = true := by
  decide +kernel
def t160871 : CertTree := (.branch false t190583 [(1,t190584),(7,t190585)])
theorem t160871_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,11,0,2,4] [] [] t160871 = true := by
  dsimp only [t160871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190583_ok,t190584_ok,t190585_ok]
  decide +kernel
def t160870 : CertTree := (.advance 0 2 t190582)
theorem t160870_ok : checkTreeNode 11 72 12 [1,11,9,5,3,7,0,0,2,4] [] [] t160870 = true := by
  dsimp only [t160870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190582_ok]
  decide +kernel
def t160869 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160869_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,0,0,2,4] [11] [] t160869 = true := by
  decide +kernel
def t160868 : CertTree := (.conflictDup 4 6 7 9)
theorem t160868_ok : checkTreeNode 11 72 12 [1,0,7,5,3,10,9,11,2,4] [] [] t160868 = true := by
  decide +kernel
def t160867 : CertTree := (.conflictDup 0 3 5 7)
theorem t160867_ok : checkTreeNode 11 72 12 [1,11,7,5,3,10,9,0,2,4] [] [] t160867 = true := by
  decide +kernel
def t160866 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160866_ok : checkTreeNode 11 72 12 [1,0,7,5,3,10,9,0,2,4] [11] [] t160866 = true := by
  decide +kernel
def t124601 : CertTree := (.dual 8 [(1,p 0x1a5922082),(1,p 0x1238a1082)] [])
theorem t124601_ok : checkTreeNode 11 72 11 [1,0,0,0,3,5,10,7,2,4] [] [] t124601 = true := by
  decide +kernel
def t124600 : CertTree := (.conflictDup 3 5 7 10)
theorem t124600_ok : checkTreeNode 11 72 11 [1,0,0,10,3,5,0,7,2,4] [] [] t124600 = true := by
  decide +kernel
def t124599 : CertTree := (.branch false t160921 [(1,t160922),(3,t160923),(6,t160924)])
theorem t124599_ok : checkTreeNode 11 72 11 [1,0,10,0,3,5,0,7,2,4] [] [] t124599 = true := by
  dsimp only [t124599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160921_ok,t160922_ok,t160923_ok,t160924_ok]
  decide +kernel
def t124598 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t124598_ok : checkTreeNode 11 72 11 [1,10,0,0,3,5,0,7,2,4] [] [] t124598 = true := by
  decide +kernel
def t124597 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t124597_ok : checkTreeNode 11 72 11 [1,0,0,0,3,5,0,7,2,4] [10] [] t124597 = true := by
  decide +kernel
def t124596 : CertTree := (.conflictDup 5 7 7 9)
theorem t124596_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,7,10,2,4] [] [] t124596 = true := by
  decide +kernel
def t124595 : CertTree := (.branch false t160918 [(1,t160919),(7,t160920)])
theorem t124595_ok : checkTreeNode 11 72 11 [1,0,9,10,3,5,7,0,2,4] [] [] t124595 = true := by
  dsimp only [t124595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160918_ok,t160919_ok,t160920_ok]
  decide +kernel
def t124594 : CertTree := (.advance 0 2 t160917)
theorem t124594_ok : checkTreeNode 11 72 11 [1,10,9,0,3,5,7,0,2,4] [] [] t124594 = true := by
  dsimp only [t124594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160917_ok]
  decide +kernel
def t124593 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t124593_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,7,0,2,4] [10] [] t124593 = true := by
  decide +kernel
def t124592 : CertTree := (.branch false t160913 [(2,t160914),(3,t160915),(7,t160916)])
theorem t124592_ok : checkTreeNode 11 72 11 [1,9,0,0,3,5,7,0,2,4] [] [] t124592 = true := by
  dsimp only [t124592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160913_ok,t160914_ok,t160915_ok,t160916_ok]
  decide +kernel
def t124591 : CertTree := (.branch false t160909 [(1,t160910),(2,t160911),(7,t160912)])
theorem t124591_ok : checkTreeNode 11 72 11 [1,0,0,7,3,5,9,0,2,4] [] [] t124591 = true := by
  dsimp only [t124591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160909_ok,t160910_ok,t160911_ok,t160912_ok]
  decide +kernel
def t124590 : CertTree := (.branch false t160905 [(1,t160906),(6,t160907),(7,t160908)])
theorem t124590_ok : checkTreeNode 11 72 11 [1,0,9,7,3,5,0,0,2,4] [] [] t124590 = true := by
  dsimp only [t124590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160905_ok,t160906_ok,t160907_ok,t160908_ok]
  decide +kernel
def t124589 : CertTree := (.conflictDup 5 7 7 10)
theorem t124589_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,10,9,2,4] [] [] t124589 = true := by
  decide +kernel
def t124588 : CertTree := (.advance 7 9 t160904)
theorem t124588_ok : checkTreeNode 11 72 11 [1,0,7,10,3,5,0,9,2,4] [] [] t124588 = true := by
  dsimp only [t124588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160904_ok]
  decide +kernel
def t124587 : CertTree := (.conflictDup 0 2 7 9)
theorem t124587_ok : checkTreeNode 11 72 11 [1,10,7,0,3,5,0,9,2,4] [] [] t124587 = true := by
  decide +kernel
def t124586 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t124586_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,0,9,2,4] [10] [] t124586 = true := by
  decide +kernel
def t124585 : CertTree := (.branch false t160901 [(1,t160902),(3,t160903)])
theorem t124585_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,9,10,2,4] [] [] t124585 = true := by
  dsimp only [t124585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160901_ok,t160902_ok,t160903_ok]
  decide +kernel
def t124584 : CertTree := (.conflictDup 2 4 4 7)
theorem t124584_ok : checkTreeNode 11 72 11 [1,0,7,10,3,5,9,0,2,4] [] [] t124584 = true := by
  decide +kernel
def t124583 : CertTree := (.conflictDup 1 3 4 7)
theorem t124583_ok : checkTreeNode 11 72 11 [1,10,7,0,3,5,9,0,2,4] [] [] t124583 = true := by
  decide +kernel
def t124582 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t124582_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,9,0,2,4] [10] [] t124582 = true := by
  decide +kernel
def t124581 : CertTree := (.conflictDup 2 4 7 10)
theorem t124581_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,0,10,2,4] [] [] t124581 = true := by
  decide +kernel
def t124580 : CertTree := (.branch false t160898 [(1,t160899),(7,t160900)])
theorem t124580_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,10,0,2,4] [] [] t124580 = true := by
  dsimp only [t124580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160898_ok,t160899_ok,t160900_ok]
  decide +kernel
def t124579 : CertTree := (.conflictDup 1 3 3 6)
theorem t124579_ok : checkTreeNode 11 72 11 [1,10,7,9,3,5,0,0,2,4] [] [] t124579 = true := by
  decide +kernel
def t124578 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124578_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,0,0,2,4] [10] [] t124578 = true := by
  decide +kernel
def t124577 : CertTree := (.branch false t160894 [(3,t160895),(6,t160896),(7,t160897)])
theorem t124577_ok : checkTreeNode 11 72 11 [1,9,7,0,3,5,0,0,2,4] [] [] t124577 = true := by
  dsimp only [t124577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160894_ok,t160895_ok,t160896_ok,t160897_ok]
  decide +kernel
def t124576 : CertTree := (.branch false t160890 [(1,t160891),(2,t160892),(5,t160893)])
theorem t124576_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,10,7,2,4] [] [] t124576 = true := by
  dsimp only [t124576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160890_ok,t160891_ok,t160892_ok,t160893_ok]
  decide +kernel
def t124575 : CertTree := (.conflictDup 4 6 7 10)
theorem t124575_ok : checkTreeNode 11 72 11 [1,0,0,5,3,10,0,7,2,4] [] [] t124575 = true := by
  decide +kernel
def t124574 : CertTree := (.branch false t160886 [(1,t160887),(5,t160888),(6,t160889)])
theorem t124574_ok : checkTreeNode 11 72 11 [1,0,10,5,3,0,0,7,2,4] [] [] t124574 = true := by
  dsimp only [t124574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160886_ok,t160887_ok,t160888_ok,t160889_ok]
  decide +kernel
def t124573 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t124573_ok : checkTreeNode 11 72 11 [1,10,0,5,3,0,0,7,2,4] [] [] t124573 = true := by
  decide +kernel
def t124572 : CertTree := (.dual 16 [(1,p 0x2a99262863106962882),(2,p 0x1334631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t124572_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,0,7,2,4] [10] [] t124572 = true := by
  decide +kernel
def t124571 : CertTree := (.conflictDup 3 6 6 9)
theorem t124571_ok : checkTreeNode 11 72 11 [1,0,0,5,3,10,7,9,2,4] [] [] t124571 = true := by
  decide +kernel
def t124570 : CertTree := (.conflictDup 2 4 7 10)
theorem t124570_ok : checkTreeNode 11 72 11 [1,0,10,5,3,0,7,9,2,4] [] [] t124570 = true := by
  decide +kernel
def t124569 : CertTree := (.conflictDup 0 2 7 9)
theorem t124569_ok : checkTreeNode 11 72 11 [1,10,0,5,3,0,7,9,2,4] [] [] t124569 = true := by
  decide +kernel
def t124568 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t124568_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,7,9,2,4] [10] [] t124568 = true := by
  decide +kernel
def t124567 : CertTree := (.conflictDup 5 7 7 10)
theorem t124567_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,7,10,2,4] [] [] t124567 = true := by
  decide +kernel
def t124566 : CertTree := (.branch false t160883 [(1,t160884),(7,t160885)])
theorem t124566_ok : checkTreeNode 11 72 11 [1,0,10,5,3,9,7,0,2,4] [] [] t124566 = true := by
  dsimp only [t124566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160883_ok,t160884_ok,t160885_ok]
  decide +kernel
def t124565 : CertTree := (.advance 0 2 t160882)
theorem t124565_ok : checkTreeNode 11 72 11 [1,10,0,5,3,9,7,0,2,4] [] [] t124565 = true := by
  dsimp only [t124565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160882_ok]
  decide +kernel
def t124564 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124564_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,7,0,2,4] [10] [] t124564 = true := by
  decide +kernel
def t124563 : CertTree := (.conflictDup 2 5 6 8)
theorem t124563_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,7,10,2,4] [] [] t124563 = true := by
  decide +kernel
def t124562 : CertTree := (.conflictDup 2 5 5 7)
theorem t124562_ok : checkTreeNode 11 72 11 [1,0,9,5,3,10,7,0,2,4] [] [] t124562 = true := by
  decide +kernel
def t124561 : CertTree := (.advance 0 2 t160881)
theorem t124561_ok : checkTreeNode 11 72 11 [1,10,9,5,3,0,7,0,2,4] [] [] t124561 = true := by
  dsimp only [t124561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160881_ok]
  decide +kernel
def t124560 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124560_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,7,0,2,4] [10] [] t124560 = true := by
  decide +kernel
def t124559 : CertTree := (.branch false t160877 [(2,t160878),(5,t160879),(7,t160880)])
theorem t124559_ok : checkTreeNode 11 72 11 [1,9,0,5,3,0,7,0,2,4] [] [] t124559 = true := by
  dsimp only [t124559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160877_ok,t160878_ok,t160879_ok,t160880_ok]
  decide +kernel
def t124558 : CertTree := (.branch false t160873 [(1,t160874),(2,t160875),(7,t160876)])
theorem t124558_ok : checkTreeNode 11 72 11 [1,0,0,5,3,7,9,0,2,4] [] [] t124558 = true := by
  dsimp only [t124558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160873_ok,t160874_ok,t160875_ok,t160876_ok]
  decide +kernel
def t124557 : CertTree := (.branch false t160869 [(1,t160870),(6,t160871),(7,t160872)])
theorem t124557_ok : checkTreeNode 11 72 11 [1,0,9,5,3,7,0,0,2,4] [] [] t124557 = true := by
  dsimp only [t124557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160869_ok,t160870_ok,t160871_ok,t160872_ok]
  decide +kernel
def t124556 : CertTree := (.conflictDup 2 4 7 9)
theorem t124556_ok : checkTreeNode 11 72 11 [1,0,7,5,3,0,9,10,2,4] [] [] t124556 = true := by
  decide +kernel
def t124555 : CertTree := (.branch false t160866 [(1,t160867),(7,t160868)])
theorem t124555_ok : checkTreeNode 11 72 11 [1,0,7,5,3,10,9,0,2,4] [] [] t124555 = true := by
  dsimp only [t124555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160866_ok,t160867_ok,t160868_ok]
  decide +kernel
def t124554 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t124554_ok : checkTreeNode 11 72 11 [1,10,7,5,3,0,9,0,2,4] [] [] t124554 = true := by
  decide +kernel
def t124553 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124553_ok : checkTreeNode 11 72 11 [1,0,7,5,3,0,9,0,2,4] [10] [] t124553 = true := by
  decide +kernel
def t85714 : CertTree := (.branch false t124597 [(1,t124598),(2,t124599),(3,t124600),(6,t124601)])
theorem t85714_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,0,7,2,4] [] [] t85714 = true := by
  dsimp only [t85714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124597_ok,t124598_ok,t124599_ok,t124600_ok,t124601_ok]
  decide +kernel
def t85713 : CertTree := (.conflictDup 4 7 7 10)
theorem t85713_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,7,9,2,4] [] [] t85713 = true := by
  decide +kernel
def t85712 : CertTree := (.conflictDup 3 5 5 7)
theorem t85712_ok : checkTreeNode 11 72 10 [1,0,0,9,3,5,7,0,2,4] [] [] t85712 = true := by
  decide +kernel
def t85711 : CertTree := (.branch false t124593 [(1,t124594),(3,t124595),(7,t124596)])
theorem t85711_ok : checkTreeNode 11 72 10 [1,0,9,0,3,5,7,0,2,4] [] [] t85711 = true := by
  dsimp only [t85711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124593_ok,t124594_ok,t124595_ok,t124596_ok]
  decide +kernel
def t85710 : CertTree := (.advance 0 2 t124592)
theorem t85710_ok : checkTreeNode 11 72 10 [1,9,0,0,3,5,7,0,2,4] [] [] t85710 = true := by
  dsimp only [t85710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124592_ok]
  decide +kernel
def t85709 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t85709_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,7,0,2,4] [9] [] t85709 = true := by
  decide +kernel
def t85708 : CertTree := (.conflictDup 3 6 7 10)
theorem t85708_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,0,9,2,4] [] [] t85708 = true := by
  decide +kernel
def t85707 : CertTree := (.advance 3 5 t124591)
theorem t85707_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,9,0,2,4] [] [] t85707 = true := by
  dsimp only [t85707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124591_ok]
  decide +kernel
def t85706 : CertTree := (.advance 3 5 t124590)
theorem t85706_ok : checkTreeNode 11 72 10 [1,0,9,7,3,5,0,0,2,4] [] [] t85706 = true := by
  dsimp only [t85706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124590_ok]
  decide +kernel
def t85705 : CertTree := (.conflictDup 0 2 3 5)
theorem t85705_ok : checkTreeNode 11 72 10 [1,9,0,7,3,5,0,0,2,4] [] [] t85705 = true := by
  decide +kernel
def t85704 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t85704_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,0,0,2,4] [9] [] t85704 = true := by
  decide +kernel
def t85703 : CertTree := (.branch false t124586 [(1,t124587),(3,t124588),(6,t124589)])
theorem t85703_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,0,9,2,4] [] [] t85703 = true := by
  dsimp only [t85703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124586_ok,t124587_ok,t124588_ok,t124589_ok]
  decide +kernel
def t85702 : CertTree := (.branch false t124582 [(1,t124583),(3,t124584),(7,t124585)])
theorem t85702_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,9,0,2,4] [] [] t85702 = true := by
  dsimp only [t85702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124582_ok,t124583_ok,t124584_ok,t124585_ok]
  decide +kernel
def t85701 : CertTree := (.branch false t124578 [(1,t124579),(6,t124580),(7,t124581)])
theorem t85701_ok : checkTreeNode 11 72 10 [1,0,7,9,3,5,0,0,2,4] [] [] t85701 = true := by
  dsimp only [t85701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124578_ok,t124579_ok,t124580_ok,t124581_ok]
  decide +kernel
def t85700 : CertTree := (.advance 0 2 t124577)
theorem t85700_ok : checkTreeNode 11 72 10 [1,9,7,0,3,5,0,0,2,4] [] [] t85700 = true := by
  dsimp only [t85700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124577_ok]
  decide +kernel
def t85699 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t85699_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,0,0,2,4] [9] [] t85699 = true := by
  decide +kernel
def t85698 : CertTree := (.branch false t124572 [(1,t124573),(2,t124574),(5,t124575),(6,t124576)])
theorem t85698_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,0,7,2,4] [] [] t85698 = true := by
  dsimp only [t85698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124572_ok,t124573_ok,t124574_ok,t124575_ok,t124576_ok]
  decide +kernel
def t85697 : CertTree := (.branch false t124568 [(1,t124569),(2,t124570),(5,t124571)])
theorem t85697_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,7,9,2,4] [] [] t85697 = true := by
  dsimp only [t85697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124568_ok,t124569_ok,t124570_ok,t124571_ok]
  decide +kernel
def t85696 : CertTree := (.branch false t124564 [(1,t124565),(2,t124566),(7,t124567)])
theorem t85696_ok : checkTreeNode 11 72 10 [1,0,0,5,3,9,7,0,2,4] [] [] t85696 = true := by
  dsimp only [t85696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124564_ok,t124565_ok,t124566_ok,t124567_ok]
  decide +kernel
def t85695 : CertTree := (.branch false t124560 [(1,t124561),(5,t124562),(7,t124563)])
theorem t85695_ok : checkTreeNode 11 72 10 [1,0,9,5,3,0,7,0,2,4] [] [] t85695 = true := by
  dsimp only [t85695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124560_ok,t124561_ok,t124562_ok,t124563_ok]
  decide +kernel
def t85694 : CertTree := (.advance 0 2 t124559)
theorem t85694_ok : checkTreeNode 11 72 10 [1,9,0,5,3,0,7,0,2,4] [] [] t85694 = true := by
  dsimp only [t85694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124559_ok]
  decide +kernel
def t85693 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t85693_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,7,0,2,4] [9] [] t85693 = true := by
  decide +kernel
def t85692 : CertTree := (.conflictDup 3 6 7 10)
theorem t85692_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,0,9,2,4] [] [] t85692 = true := by
  decide +kernel
def t85691 : CertTree := (.advance 4 6 t124558)
theorem t85691_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,9,0,2,4] [] [] t85691 = true := by
  dsimp only [t85691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124558_ok]
  decide +kernel
def t85690 : CertTree := (.advance 4 6 t124557)
theorem t85690_ok : checkTreeNode 11 72 10 [1,0,9,5,3,7,0,0,2,4] [] [] t85690 = true := by
  dsimp only [t85690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124557_ok]
  decide +kernel
def t85689 : CertTree := (.conflictDup 0 2 4 6)
theorem t85689_ok : checkTreeNode 11 72 10 [1,9,0,5,3,7,0,0,2,4] [] [] t85689 = true := by
  decide +kernel
def t85688 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t85688_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,0,0,2,4] [9] [] t85688 = true := by
  decide +kernel
def t85687 : CertTree := (.conflictDup 2 5 7 10)
theorem t85687_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,0,9,2,4] [] [] t85687 = true := by
  decide +kernel
def t85686 : CertTree := (.branch false t124553 [(1,t124554),(5,t124555),(7,t124556)])
theorem t85686_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,9,0,2,4] [] [] t85686 = true := by
  dsimp only [t85686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124553_ok,t124554_ok,t124555_ok,t124556_ok]
  decide +kernel
def t85685 : CertTree := (.conflictDup 2 4 4 6)
theorem t85685_ok : checkTreeNode 11 72 10 [1,0,7,5,3,9,0,0,2,4] [] [] t85685 = true := by
  decide +kernel
def t85684 : CertTree := (.dual 10001 [(1429,p 0x5533c63143188),(1428,p 0x99e318c),(2857,p 0x1e318c)] [])
theorem t85684_ok : checkTreeNode 11 72 10 [1,9,7,5,3,0,0,0,2,4] [] [] t85684 = true := by
  decide +kernel
def t85683 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t85683_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,0,0,2,4] [9] [] t85683 = true := by
  decide +kernel
def t51373 : CertTree := (.advance 7 9 t85714)
theorem t51373_ok : checkTreeNode 11 72 9 [1,0,0,0,3,5,0,7,2,4] [] [] t51373 = true := by
  dsimp only [t51373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85714_ok]
  decide +kernel
def t51372 : CertTree := (.branch false t85709 [(1,t85710),(2,t85711),(3,t85712),(7,t85713)])
theorem t51372_ok : checkTreeNode 11 72 9 [1,0,0,0,3,5,7,0,2,4] [] [] t51372 = true := by
  dsimp only [t51372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85709_ok,t85710_ok,t85711_ok,t85712_ok,t85713_ok]
  decide +kernel
def t51371 : CertTree := (.branch false t85704 [(1,t85705),(2,t85706),(6,t85707),(7,t85708)])
theorem t51371_ok : checkTreeNode 11 72 9 [1,0,0,7,3,5,0,0,2,4] [] [] t51371 = true := by
  dsimp only [t51371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85704_ok,t85705_ok,t85706_ok,t85707_ok,t85708_ok]
  decide +kernel
def t51370 : CertTree := (.branch false t85699 [(1,t85700),(3,t85701),(6,t85702),(7,t85703)])
theorem t51370_ok : checkTreeNode 11 72 9 [1,0,7,0,3,5,0,0,2,4] [] [] t51370 = true := by
  dsimp only [t51370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85699_ok,t85700_ok,t85701_ok,t85702_ok,t85703_ok]
  decide +kernel
def t51369 : CertTree := (.advance 7 9 t85698)
theorem t51369_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,0,7,2,4] [] [] t51369 = true := by
  dsimp only [t51369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85698_ok]
  decide +kernel
def t51368 : CertTree := (.branch false t85693 [(1,t85694),(2,t85695),(5,t85696),(7,t85697)])
theorem t51368_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,7,0,2,4] [] [] t51368 = true := by
  dsimp only [t51368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85693_ok,t85694_ok,t85695_ok,t85696_ok,t85697_ok]
  decide +kernel
def t51367 : CertTree := (.branch false t85688 [(1,t85689),(2,t85690),(6,t85691),(7,t85692)])
theorem t51367_ok : checkTreeNode 11 72 9 [1,0,0,5,3,7,0,0,2,4] [] [] t51367 = true := by
  dsimp only [t51367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85688_ok,t85689_ok,t85690_ok,t85691_ok,t85692_ok]
  decide +kernel
def t51366 : CertTree := (.branch false t85683 [(1,t85684),(5,t85685),(6,t85686),(7,t85687)])
theorem t51366_ok : checkTreeNode 11 72 9 [1,0,7,5,3,0,0,0,2,4] [] [] t51366 = true := by
  dsimp only [t51366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85683_ok,t85684_ok,t85685_ok,t85686_ok,t85687_ok]
  decide +kernel
def t26345 : CertTree := (.advance 4 6 t51373)
theorem t26345_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,7,2,4] [] [] t26345 = true := by
  dsimp only [t26345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51373_ok]
  decide +kernel
def t26344 : CertTree := (.advance 4 6 t51372)
theorem t26344_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,7,0,2,4] [] [] t26344 = true := by
  dsimp only [t26344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51372_ok]
  decide +kernel
def t26343 : CertTree := (.advance 4 6 t51371)
theorem t26343_ok : checkTreeNode 11 72 8 [1,0,0,7,3,5,0,0,2,4] [] [] t26343 = true := by
  dsimp only [t26343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51371_ok]
  decide +kernel
def t26342 : CertTree := (.advance 4 6 t51370)
theorem t26342_ok : checkTreeNode 11 72 8 [1,0,7,0,3,5,0,0,2,4] [] [] t26342 = true := by
  dsimp only [t26342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51370_ok]
  decide +kernel
def t26341 : CertTree := (.conflictDup 0 2 4 6)
theorem t26341_ok : checkTreeNode 11 72 8 [1,7,0,0,3,5,0,0,2,4] [] [] t26341 = true := by
  decide +kernel
def t26340 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t26340_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,0,2,4] [7] [] t26340 = true := by
  decide +kernel
def t26339 : CertTree := (.advance 3 5 t51369)
theorem t26339_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,0,7,2,4] [] [] t26339 = true := by
  dsimp only [t26339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51369_ok]
  decide +kernel
def t26338 : CertTree := (.advance 3 5 t51368)
theorem t26338_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,7,0,2,4] [] [] t26338 = true := by
  dsimp only [t26338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51368_ok]
  decide +kernel
def t26337 : CertTree := (.advance 3 5 t51367)
theorem t26337_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,0,0,2,4] [] [] t26337 = true := by
  dsimp only [t26337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51367_ok]
  decide +kernel
def t26336 : CertTree := (.advance 3 5 t51366)
theorem t26336_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,0,0,2,4] [] [] t26336 = true := by
  dsimp only [t26336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51366_ok]
  decide +kernel
def t26335 : CertTree := (.conflictDup 0 2 3 5)
theorem t26335_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,0,0,2,4] [] [] t26335 = true := by
  decide +kernel
def t26334 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t26334_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,0,0,2,4] [7] [] t26334 = true := by
  decide +kernel
def t10799 : CertTree := (.branch false t26340 [(1,t26341),(2,t26342),(3,t26343),(6,t26344),(7,t26345)])
theorem t10799_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,0,2,4] [] [] t10799 = true := by
  dsimp only [t10799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26340_ok,t26341_ok,t26342_ok,t26343_ok,t26344_ok,t26345_ok]
  decide +kernel
def t10798 : CertTree := (.branch false t26334 [(1,t26335),(2,t26336),(5,t26337),(6,t26338),(7,t26339)])
theorem t10798_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,0,2,4] [] [] t10798 = true := by
  dsimp only [t10798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26334_ok,t26335_ok,t26336_ok,t26337_ok,t26338_ok,t26339_ok]
  decide +kernel
def t3437 : CertTree := (.advance 8 10 t10799)
theorem t3437_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,0,2,4] [] [] t3437 = true := by
  dsimp only [t3437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10799_ok]
  decide +kernel
def t3436 : CertTree := (.advance 8 10 t10798)
theorem t3436_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,0,2,4] [] [] t3436 = true := by
  dsimp only [t3436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10798_ok]
  decide +kernel
end Pure11L72
