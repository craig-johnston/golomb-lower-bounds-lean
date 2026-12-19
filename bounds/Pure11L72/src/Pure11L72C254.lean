import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230525 : CertTree := (.conflictDup 2 6 6 9)
theorem t230525_ok : checkTreeNode 11 72 19 [3,10,1,18,6,2,15,7,5,4] [] [] t230525 = true := by
  decide +kernel
def t230524 : CertTree := (.dual 1 [] [])
theorem t230524_ok : checkTreeNode 11 72 19 [3,10,1,0,6,2,15,7,5,4] [18] [] t230524 = true := by
  decide +kernel
def t230224 : CertTree := (.branch false t230524 [(3,t230525)])
theorem t230224_ok : checkTreeNode 11 72 18 [3,10,1,0,6,2,15,7,5,4] [] [] t230224 = true := by
  dsimp only [t230224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230524_ok,t230525_ok]
  decide +kernel
def t229592 : CertTree := (.advance 5 7 t230224)
theorem t229592_ok : checkTreeNode 11 72 17 [3,10,1,0,6,2,15,7,5,4] [] [] t229592 = true := by
  dsimp only [t229592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230224_ok]
  decide +kernel
def t227984 : CertTree := (.advance 7 10 t229592)
theorem t227984_ok : checkTreeNode 11 72 16 [3,10,1,0,6,2,15,7,5,4] [] [] t227984 = true := by
  dsimp only [t227984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229592_ok]
  decide +kernel
def t227983 : CertTree := (.conflictDup 2 4 7 10)
theorem t227983_ok : checkTreeNode 11 72 16 [3,10,1,15,6,2,0,7,5,4] [] [] t227983 = true := by
  decide +kernel
def t227982 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t227982_ok : checkTreeNode 11 72 16 [3,10,1,0,6,2,0,7,5,4] [15] [] t227982 = true := by
  decide +kernel
def t224836 : CertTree := (.branch false t227982 [(3,t227983),(6,t227984)])
theorem t224836_ok : checkTreeNode 11 72 15 [3,10,1,0,6,2,0,7,5,4] [] [] t224836 = true := by
  dsimp only [t224836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227982_ok,t227983_ok,t227984_ok]
  decide +kernel
def t217825 : CertTree := (.advance 0 3 t224836)
theorem t217825_ok : checkTreeNode 11 72 14 [3,10,1,0,6,2,0,7,5,4] [] [] t217825 = true := by
  dsimp only [t217825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224836_ok]
  decide +kernel
def t217824 : CertTree := (.conflictDup 1 4 7 9)
theorem t217824_ok : checkTreeNode 11 72 14 [3,11,1,6,0,2,8,13,5,4] [] [] t217824 = true := by
  decide +kernel
def t217823 : CertTree := (.conflictDup 0 3 4 6)
theorem t217823_ok : checkTreeNode 11 72 14 [3,11,1,6,13,2,8,0,5,4] [] [] t217823 = true := by
  decide +kernel
def t217822 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217822_ok : checkTreeNode 11 72 14 [3,11,1,6,0,2,8,0,5,4] [13] [] t217822 = true := by
  decide +kernel
def t217821 : CertTree := (.conflictDup 4 7 7 10)
theorem t217821_ok : checkTreeNode 11 72 14 [3,8,1,0,5,2,13,6,10,4] [] [] t217821 = true := by
  decide +kernel
def t217820 : CertTree := (.conflictDup 2 4 8 10)
theorem t217820_ok : checkTreeNode 11 72 14 [3,8,1,13,5,2,0,6,10,4] [] [] t217820 = true := by
  decide +kernel
def t217819 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t217819_ok : checkTreeNode 11 72 14 [3,8,1,0,5,2,0,6,10,4] [13] [] t217819 = true := by
  decide +kernel
def t203437 : CertTree := (.advance 0 2 t217825)
theorem t203437_ok : checkTreeNode 11 72 13 [3,10,1,0,6,2,0,7,5,4] [] [] t203437 = true := by
  dsimp only [t203437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217825_ok]
  decide +kernel
def t203436 : CertTree := (.branch false t217822 [(4,t217823),(7,t217824)])
theorem t203436_ok : checkTreeNode 11 72 13 [3,11,1,6,0,2,8,0,5,4] [] [] t203436 = true := by
  dsimp only [t203436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217822_ok,t217823_ok,t217824_ok]
  decide +kernel
def t203435 : CertTree := (.branch false t217819 [(3,t217820),(6,t217821)])
theorem t203435_ok : checkTreeNode 11 72 13 [3,8,1,0,5,2,0,6,10,4] [] [] t203435 = true := by
  dsimp only [t203435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217819_ok,t217820_ok,t217821_ok]
  decide +kernel
def t177376 : CertTree := (.advance 7 9 t203437)
theorem t177376_ok : checkTreeNode 11 72 12 [3,10,1,0,6,2,0,7,5,4] [] [] t177376 = true := by
  dsimp only [t177376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203437_ok]
  decide +kernel
def t177375 : CertTree := (.dual 9999 [(833,p 0x1e314818a3162082),(417,p 0x1a314818a3122082),(208,p 0x1a294814a3122082),(209,p 0x1884)] [])
theorem t177375_ok : checkTreeNode 11 72 12 [3,0,1,6,0,2,8,11,5,4] [] [] t177375 = true := by
  decide +kernel
def t177374 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177374_ok : checkTreeNode 11 72 12 [3,0,1,6,11,2,8,0,5,4] [] [] t177374 = true := by
  decide +kernel
def t177373 : CertTree := (.advance 1 3 t203436)
theorem t177373_ok : checkTreeNode 11 72 12 [3,11,1,6,0,2,8,0,5,4] [] [] t177373 = true := by
  dsimp only [t177373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203436_ok]
  decide +kernel
def t177372 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177372_ok : checkTreeNode 11 72 12 [3,0,1,6,0,2,8,0,5,4] [11] [] t177372 = true := by
  decide +kernel
def t177371 : CertTree := (.advance 0 3 t203435)
theorem t177371_ok : checkTreeNode 11 72 12 [3,8,1,0,5,2,0,6,10,4] [] [] t177371 = true := by
  dsimp only [t177371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203435_ok]
  decide +kernel
def t143081 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143081_ok : checkTreeNode 11 72 11 [4,0,1,0,7,2,10,6,5,3] [] [] t143081 = true := by
  decide +kernel
def t143080 : CertTree := (.conflictDup 2 4 7 9)
theorem t143080_ok : checkTreeNode 11 72 11 [4,0,1,10,7,2,0,6,5,3] [] [] t143080 = true := by
  decide +kernel
def t143079 : CertTree := (.conflictDup 0 2 7 10)
theorem t143079_ok : checkTreeNode 11 72 11 [4,10,1,0,7,2,0,6,5,3] [] [] t143079 = true := by
  decide +kernel
def t143078 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143078_ok : checkTreeNode 11 72 11 [4,0,1,0,7,2,0,6,5,3] [10] [] t143078 = true := by
  decide +kernel
def t143077 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143077_ok : checkTreeNode 11 72 11 [4,0,1,6,0,2,9,10,5,3] [] [] t143077 = true := by
  decide +kernel
def t143076 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143076_ok : checkTreeNode 11 72 11 [4,0,1,6,10,2,9,0,5,3] [] [] t143076 = true := by
  decide +kernel
def t143075 : CertTree := (.conflictDup 1 3 5 7)
theorem t143075_ok : checkTreeNode 11 72 11 [4,10,1,6,0,2,9,0,5,3] [] [] t143075 = true := by
  decide +kernel
def t143074 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143074_ok : checkTreeNode 11 72 11 [4,0,1,6,0,2,9,0,5,3] [10] [] t143074 = true := by
  decide +kernel
def t143073 : CertTree := (.conflictDup 4 7 7 10)
theorem t143073_ok : checkTreeNode 11 72 11 [4,0,1,0,5,2,10,8,6,3] [] [] t143073 = true := by
  decide +kernel
def t143072 : CertTree := (.conflictDup 3 6 7 10)
theorem t143072_ok : checkTreeNode 11 72 11 [4,0,1,10,5,2,0,8,6,3] [] [] t143072 = true := by
  decide +kernel
def t143071 : CertTree := (.conflictDup 0 2 7 9)
theorem t143071_ok : checkTreeNode 11 72 11 [4,10,1,0,5,2,0,8,6,3] [] [] t143071 = true := by
  decide +kernel
def t143070 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143070_ok : checkTreeNode 11 72 11 [4,0,1,0,5,2,0,8,6,3] [10] [] t143070 = true := by
  decide +kernel
def t143069 : CertTree := (.conflictDup 0 3 8 10)
theorem t143069_ok : checkTreeNode 11 72 11 [4,8,1,0,5,2,0,6,10,3] [] [] t143069 = true := by
  decide +kernel
def t143068 : CertTree := (.conflictDup 0 2 5 7)
theorem t143068_ok : checkTreeNode 11 72 11 [4,8,1,0,5,2,10,6,0,3] [] [] t143068 = true := by
  decide +kernel
def t143067 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t143067_ok : checkTreeNode 11 72 11 [4,8,1,10,5,2,0,6,0,3] [] [] t143067 = true := by
  decide +kernel
def t143066 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143066_ok : checkTreeNode 11 72 11 [4,8,1,0,5,2,0,6,0,3] [10] [] t143066 = true := by
  decide +kernel
def t143058 : CertTree := (.conflictDup 5 7 7 9)
theorem t143058_ok : checkTreeNode 11 72 11 [3,0,1,0,6,2,10,7,5,4] [] [] t143058 = true := by
  decide +kernel
def t143057 : CertTree := (.conflictDup 3 5 7 10)
theorem t143057_ok : checkTreeNode 11 72 11 [3,0,1,10,6,2,0,7,5,4] [] [] t143057 = true := by
  decide +kernel
def t143056 : CertTree := (.advance 1 3 t177376)
theorem t143056_ok : checkTreeNode 11 72 11 [3,10,1,0,6,2,0,7,5,4] [] [] t143056 = true := by
  dsimp only [t143056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177376_ok]
  decide +kernel
def t143055 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143055_ok : checkTreeNode 11 72 11 [3,0,1,0,6,2,0,7,5,4] [10] [] t143055 = true := by
  decide +kernel
def t143054 : CertTree := (.branch false t177372 [(1,t177373),(4,t177374),(7,t177375)])
theorem t143054_ok : checkTreeNode 11 72 11 [3,0,1,6,0,2,8,0,5,4] [] [] t143054 = true := by
  dsimp only [t143054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177372_ok,t177373_ok,t177374_ok,t177375_ok]
  decide +kernel
def t143053 : CertTree := (.advance 0 2 t177371)
theorem t143053_ok : checkTreeNode 11 72 11 [3,8,1,0,5,2,0,6,10,4] [] [] t143053 = true := by
  dsimp only [t143053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177371_ok]
  decide +kernel
def t143052 : CertTree := (.conflictDup 0 3 5 7)
theorem t143052_ok : checkTreeNode 11 72 11 [3,8,1,0,5,2,10,6,0,4] [] [] t143052 = true := by
  decide +kernel
def t143051 : CertTree := (.conflictDup 0 2 2 4)
theorem t143051_ok : checkTreeNode 11 72 11 [3,8,1,10,5,2,0,6,0,4] [] [] t143051 = true := by
  decide +kernel
def t143050 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143050_ok : checkTreeNode 11 72 11 [3,8,1,0,5,2,0,6,0,4] [10] [] t143050 = true := by
  decide +kernel
def t103647 : CertTree := (.branch false t143078 [(1,t143079),(3,t143080),(6,t143081)])
theorem t103647_ok : checkTreeNode 11 72 10 [4,0,1,0,7,2,0,6,5,3] [] [] t103647 = true := by
  dsimp only [t103647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143078_ok,t143079_ok,t143080_ok,t143081_ok]
  decide +kernel
def t103646 : CertTree := (.dual 6 [(1,p 0x1324e61a314818a3122082)] [])
theorem t103646_ok : checkTreeNode 11 72 10 [4,0,1,6,0,2,0,9,5,3] [] [] t103646 = true := by
  decide +kernel
def t103645 : CertTree := (.branch false t143074 [(1,t143075),(4,t143076),(7,t143077)])
theorem t103645_ok : checkTreeNode 11 72 10 [4,0,1,6,0,2,9,0,5,3] [] [] t103645 = true := by
  dsimp only [t103645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143074_ok,t143075_ok,t143076_ok,t143077_ok]
  decide +kernel
def t103644 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103644_ok : checkTreeNode 11 72 10 [4,0,1,6,9,2,0,0,5,3] [] [] t103644 = true := by
  decide +kernel
def t103643 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t103643_ok : checkTreeNode 11 72 10 [4,9,1,6,0,2,0,0,5,3] [] [] t103643 = true := by
  decide +kernel
def t103642 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103642_ok : checkTreeNode 11 72 10 [4,0,1,6,0,2,0,0,5,3] [9] [] t103642 = true := by
  decide +kernel
def t103641 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103641_ok : checkTreeNode 11 72 10 [4,0,1,0,6,2,9,5,7,3] [] [] t103641 = true := by
  decide +kernel
def t103640 : CertTree := (.conflictDup 2 4 8 10)
theorem t103640_ok : checkTreeNode 11 72 10 [4,0,1,9,6,2,0,5,7,3] [] [] t103640 = true := by
  decide +kernel
def t103639 : CertTree := (.conflictDup 1 3 8 10)
theorem t103639_ok : checkTreeNode 11 72 10 [4,9,1,0,6,2,0,5,7,3] [] [] t103639 = true := by
  decide +kernel
def t103638 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103638_ok : checkTreeNode 11 72 10 [4,0,1,0,6,2,0,5,7,3] [9] [] t103638 = true := by
  decide +kernel
def t103637 : CertTree := (.branch false t143070 [(1,t143071),(3,t143072),(6,t143073)])
theorem t103637_ok : checkTreeNode 11 72 10 [4,0,1,0,5,2,0,8,6,3] [] [] t103637 = true := by
  dsimp only [t103637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143070_ok,t143071_ok,t143072_ok,t143073_ok]
  decide +kernel
def t103636 : CertTree := (.conflictDup 5 7 8 10)
theorem t103636_ok : checkTreeNode 11 72 10 [4,0,1,0,5,2,9,6,8,3] [] [] t103636 = true := by
  decide +kernel
def t103635 : CertTree := (.conflictDup 2 6 7 10)
theorem t103635_ok : checkTreeNode 11 72 10 [4,0,1,9,5,2,0,6,8,3] [] [] t103635 = true := by
  decide +kernel
def t103634 : CertTree := (.conflictDup 0 3 7 9)
theorem t103634_ok : checkTreeNode 11 72 10 [4,9,1,0,5,2,0,6,8,3] [] [] t103634 = true := by
  decide +kernel
def t103633 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103633_ok : checkTreeNode 11 72 10 [4,0,1,0,5,2,0,6,8,3] [9] [] t103633 = true := by
  decide +kernel
def t103632 : CertTree := (.branch false t143066 [(3,t143067),(6,t143068),(8,t143069)])
theorem t103632_ok : checkTreeNode 11 72 10 [4,8,1,0,5,2,0,6,0,3] [] [] t103632 = true := by
  dsimp only [t103632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143066_ok,t143067_ok,t143068_ok,t143069_ok]
  decide +kernel
def t103620 : CertTree := (.branch false t143055 [(1,t143056),(3,t143057),(6,t143058)])
theorem t103620_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,0,7,5,4] [] [] t103620 = true := by
  dsimp only [t103620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143055_ok,t143056_ok,t143057_ok,t143058_ok]
  decide +kernel
def t103619 : CertTree := (.advance 5 7 t143054)
theorem t103619_ok : checkTreeNode 11 72 10 [3,0,1,6,0,2,8,0,5,4] [] [] t103619 = true := by
  dsimp only [t103619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143054_ok]
  decide +kernel
def t103618 : CertTree := (.conflictDup 5 7 8 10)
theorem t103618_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,9,5,7,4] [] [] t103618 = true := by
  decide +kernel
def t103617 : CertTree := (.conflictDup 2 5 7 10)
theorem t103617_ok : checkTreeNode 11 72 10 [3,0,1,9,6,2,0,5,7,4] [] [] t103617 = true := by
  decide +kernel
def t103616 : CertTree := (.conflictDup 0 2 7 9)
theorem t103616_ok : checkTreeNode 11 72 10 [3,9,1,0,6,2,0,5,7,4] [] [] t103616 = true := by
  decide +kernel
def t103615 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103615_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,0,5,7,4] [9] [] t103615 = true := by
  decide +kernel
def t103614 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103614_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,9,8,6,4] [] [] t103614 = true := by
  decide +kernel
def t103613 : CertTree := (.conflictDup 2 4 8 10)
theorem t103613_ok : checkTreeNode 11 72 10 [3,0,1,9,5,2,0,8,6,4] [] [] t103613 = true := by
  decide +kernel
def t103612 : CertTree := (.conflictDup 1 3 8 10)
theorem t103612_ok : checkTreeNode 11 72 10 [3,9,1,0,5,2,0,8,6,4] [] [] t103612 = true := by
  decide +kernel
def t103611 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103611_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,0,8,6,4] [9] [] t103611 = true := by
  decide +kernel
def t103610 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103610_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,9,6,8,4] [] [] t103610 = true := by
  decide +kernel
def t103609 : CertTree := (.conflictDup 3 5 7 9)
theorem t103609_ok : checkTreeNode 11 72 10 [3,0,1,9,5,2,0,6,8,4] [] [] t103609 = true := by
  decide +kernel
def t103608 : CertTree := (.conflictDup 0 2 8 10)
theorem t103608_ok : checkTreeNode 11 72 10 [3,9,1,0,5,2,0,6,8,4] [] [] t103608 = true := by
  decide +kernel
def t103607 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103607_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,0,6,8,4] [9] [] t103607 = true := by
  decide +kernel
def t103606 : CertTree := (.branch false t143050 [(3,t143051),(6,t143052),(8,t143053)])
theorem t103606_ok : checkTreeNode 11 72 10 [3,8,1,0,5,2,0,6,0,4] [] [] t103606 = true := by
  dsimp only [t103606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143050_ok,t143051_ok,t143052_ok,t143053_ok]
  decide +kernel
def t64549 : CertTree := (.advance 4 6 t103647)
theorem t64549_ok : checkTreeNode 11 72 9 [4,0,1,0,7,2,0,6,5,3] [] [] t64549 = true := by
  dsimp only [t64549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103647_ok]
  decide +kernel
def t64548 : CertTree := (.branch false t103642 [(1,t103643),(4,t103644),(6,t103645),(7,t103646)])
theorem t64548_ok : checkTreeNode 11 72 9 [4,0,1,6,0,2,0,0,5,3] [] [] t64548 = true := by
  dsimp only [t64548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103642_ok,t103643_ok,t103644_ok,t103645_ok,t103646_ok]
  decide +kernel
def t64547 : CertTree := (.branch false t103638 [(1,t103639),(3,t103640),(6,t103641)])
theorem t64547_ok : checkTreeNode 11 72 9 [4,0,1,0,6,2,0,5,7,3] [] [] t64547 = true := by
  dsimp only [t64547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103638_ok,t103639_ok,t103640_ok,t103641_ok]
  decide +kernel
def t64546 : CertTree := (.conflictDup 0 3 8 10)
theorem t64546_ok : checkTreeNode 11 72 9 [4,6,1,0,0,2,0,5,8,3] [] [] t64546 = true := by
  decide +kernel
def t64545 : CertTree := (.conflictDup 0 2 5 7)
theorem t64545_ok : checkTreeNode 11 72 9 [4,6,1,0,0,2,8,5,0,3] [] [] t64545 = true := by
  decide +kernel
def t64544 : CertTree := (.conflictDup 0 2 4 6)
theorem t64544_ok : checkTreeNode 11 72 9 [4,6,1,0,8,2,0,5,0,3] [] [] t64544 = true := by
  decide +kernel
def t64543 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t64543_ok : checkTreeNode 11 72 9 [4,6,1,8,0,2,0,5,0,3] [] [] t64543 = true := by
  decide +kernel
def t64542 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64542_ok : checkTreeNode 11 72 9 [4,6,1,0,0,2,0,5,0,3] [8] [] t64542 = true := by
  decide +kernel
def t64541 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64541_ok : checkTreeNode 11 72 9 [4,0,1,0,0,2,5,8,6,3] [] [] t64541 = true := by
  decide +kernel
def t64540 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t64540_ok : checkTreeNode 11 72 9 [4,0,1,0,8,2,5,0,6,3] [] [] t64540 = true := by
  decide +kernel
def t64539 : CertTree := (.conflictDup 2 4 8 10)
theorem t64539_ok : checkTreeNode 11 72 9 [4,0,1,8,0,2,5,0,6,3] [] [] t64539 = true := by
  decide +kernel
def t64538 : CertTree := (.conflictDup 1 3 8 10)
theorem t64538_ok : checkTreeNode 11 72 9 [4,8,1,0,0,2,5,0,6,3] [] [] t64538 = true := by
  decide +kernel
def t64537 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64537_ok : checkTreeNode 11 72 9 [4,0,1,0,0,2,5,0,6,3] [8] [] t64537 = true := by
  decide +kernel
def t64536 : CertTree := (.advance 8 10 t103637)
theorem t64536_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,0,8,6,3] [] [] t64536 = true := by
  dsimp only [t64536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103637_ok]
  decide +kernel
def t64535 : CertTree := (.dual 9999 [(667,p 0x2a520e290614828f1c831a2882),(166,p 0x2a520e290614828d1883161882),(1500,p 0x1884)] [])
theorem t64535_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,8,0,6,3] [] [] t64535 = true := by
  decide +kernel
def t64534 : CertTree := (.conflictDup 2 4 8 10)
theorem t64534_ok : checkTreeNode 11 72 9 [4,0,1,8,5,2,0,0,6,3] [] [] t64534 = true := by
  decide +kernel
def t64533 : CertTree := (.conflictDup 1 3 8 10)
theorem t64533_ok : checkTreeNode 11 72 9 [4,8,1,0,5,2,0,0,6,3] [] [] t64533 = true := by
  decide +kernel
def t64532 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64532_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,0,0,6,3] [8] [] t64532 = true := by
  decide +kernel
def t64531 : CertTree := (.branch false t103633 [(1,t103634),(3,t103635),(6,t103636)])
theorem t64531_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,0,6,8,3] [] [] t64531 = true := by
  dsimp only [t64531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103633_ok,t103634_ok,t103635_ok,t103636_ok]
  decide +kernel
def t64530 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t64530_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,8,6,0,3] [] [] t64530 = true := by
  decide +kernel
def t64529 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t64529_ok : checkTreeNode 11 72 9 [4,0,1,8,5,2,0,6,0,3] [] [] t64529 = true := by
  decide +kernel
def t64528 : CertTree := (.advance 1 3 t103632)
theorem t64528_ok : checkTreeNode 11 72 9 [4,8,1,0,5,2,0,6,0,3] [] [] t64528 = true := by
  dsimp only [t64528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103632_ok]
  decide +kernel
def t64527 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t64527_ok : checkTreeNode 11 72 9 [4,0,1,0,5,2,0,6,0,3] [8] [] t64527 = true := by
  decide +kernel
def t64526 : CertTree := (.dual 8 [(1,p 0x88e730d24420c2104),(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108),(1,p 0x1ce71a2108)] [])
theorem t64526_ok : checkTreeNode 11 72 9 [4,5,1,0,0,2,0,7,8,3] [] [] t64526 = true := by
  decide +kernel
def t64525 : CertTree := (.conflictDup 0 3 5 7)
theorem t64525_ok : checkTreeNode 11 72 9 [4,5,1,0,0,2,8,7,0,3] [] [] t64525 = true := by
  decide +kernel
def t64524 : CertTree := (.conflictDup 0 3 4 6)
theorem t64524_ok : checkTreeNode 11 72 9 [4,5,1,0,8,2,0,7,0,3] [] [] t64524 = true := by
  decide +kernel
def t64523 : CertTree := (.conflictDup 0 2 2 4)
theorem t64523_ok : checkTreeNode 11 72 9 [4,5,1,8,0,2,0,7,0,3] [] [] t64523 = true := by
  decide +kernel
def t64522 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64522_ok : checkTreeNode 11 72 9 [4,5,1,0,0,2,0,7,0,3] [8] [] t64522 = true := by
  decide +kernel
def t64514 : CertTree := (.advance 8 10 t103620)
theorem t64514_ok : checkTreeNode 11 72 9 [3,0,1,0,6,2,0,7,5,4] [] [] t64514 = true := by
  dsimp only [t64514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103620_ok]
  decide +kernel
def t64513 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t64513_ok : checkTreeNode 11 72 9 [3,0,1,6,0,2,0,8,5,4] [] [] t64513 = true := by
  decide +kernel
def t64512 : CertTree := (.advance 8 10 t103619)
theorem t64512_ok : checkTreeNode 11 72 9 [3,0,1,6,0,2,8,0,5,4] [] [] t64512 = true := by
  dsimp only [t64512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103619_ok]
  decide +kernel
def t64511 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64511_ok : checkTreeNode 11 72 9 [3,0,1,6,8,2,0,0,5,4] [] [] t64511 = true := by
  decide +kernel
def t64510 : CertTree := (.conflictDup 1 3 8 10)
theorem t64510_ok : checkTreeNode 11 72 9 [3,8,1,6,0,2,0,0,5,4] [] [] t64510 = true := by
  decide +kernel
def t64509 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t64509_ok : checkTreeNode 11 72 9 [3,0,1,6,0,2,0,0,5,4] [8] [] t64509 = true := by
  decide +kernel
def t64508 : CertTree := (.conflictDup 5 7 8 10)
theorem t64508_ok : checkTreeNode 11 72 9 [3,0,1,0,7,2,8,5,6,4] [] [] t64508 = true := by
  decide +kernel
def t64507 : CertTree := (.conflictDup 3 5 7 10)
theorem t64507_ok : checkTreeNode 11 72 9 [3,0,1,8,7,2,0,5,6,4] [] [] t64507 = true := by
  decide +kernel
def t64506 : CertTree := (.conflictDup 0 2 7 9)
theorem t64506_ok : checkTreeNode 11 72 9 [3,8,1,0,7,2,0,5,6,4] [] [] t64506 = true := by
  decide +kernel
def t64505 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64505_ok : checkTreeNode 11 72 9 [3,0,1,0,7,2,0,5,6,4] [8] [] t64505 = true := by
  decide +kernel
def t64504 : CertTree := (.branch false t103615 [(1,t103616),(3,t103617),(6,t103618)])
theorem t64504_ok : checkTreeNode 11 72 9 [3,0,1,0,6,2,0,5,7,4] [] [] t64504 = true := by
  dsimp only [t64504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103615_ok,t103616_ok,t103617_ok,t103618_ok]
  decide +kernel
def t64503 : CertTree := (.dual 8 [(1,p 0x88e730d24420c2104),(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108),(1,p 0x1ce71a2108)] [])
theorem t64503_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,0,5,8,4] [] [] t64503 = true := by
  decide +kernel
def t64502 : CertTree := (.conflictDup 0 3 5 7)
theorem t64502_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,8,5,0,4] [] [] t64502 = true := by
  decide +kernel
def t64501 : CertTree := (.conflictDup 0 3 4 6)
theorem t64501_ok : checkTreeNode 11 72 9 [3,6,1,0,8,2,0,5,0,4] [] [] t64501 = true := by
  decide +kernel
def t64500 : CertTree := (.conflictDup 0 2 2 4)
theorem t64500_ok : checkTreeNode 11 72 9 [3,6,1,8,0,2,0,5,0,4] [] [] t64500 = true := by
  decide +kernel
def t64499 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64499_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,0,5,0,4] [8] [] t64499 = true := by
  decide +kernel
def t64498 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64498_ok : checkTreeNode 11 72 9 [3,0,1,0,0,2,5,8,6,4] [] [] t64498 = true := by
  decide +kernel
def t64497 : CertTree := (.conflictDup 4 6 8 10)
theorem t64497_ok : checkTreeNode 11 72 9 [3,0,1,0,8,2,5,0,6,4] [] [] t64497 = true := by
  decide +kernel
def t64496 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64496_ok : checkTreeNode 11 72 9 [3,0,1,8,0,2,5,0,6,4] [] [] t64496 = true := by
  decide +kernel
def t64495 : CertTree := (.dual 9 [(1,p 0x15250710830f24420c2104),(3,p 0x84206922106)] [])
theorem t64495_ok : checkTreeNode 11 72 9 [3,8,1,0,0,2,5,0,6,4] [] [] t64495 = true := by
  decide +kernel
def t64494 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64494_ok : checkTreeNode 11 72 9 [3,0,1,0,0,2,5,0,6,4] [8] [] t64494 = true := by
  decide +kernel
def t64493 : CertTree := (.branch false t103611 [(1,t103612),(3,t103613),(6,t103614)])
theorem t64493_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,8,6,4] [] [] t64493 = true := by
  dsimp only [t64493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103611_ok,t103612_ok,t103613_ok,t103614_ok]
  decide +kernel
def t64492 : CertTree := (.conflictDup 5 7 8 10)
theorem t64492_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,8,0,6,4] [] [] t64492 = true := by
  decide +kernel
def t64491 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64491_ok : checkTreeNode 11 72 9 [3,0,1,8,5,2,0,0,6,4] [] [] t64491 = true := by
  decide +kernel
def t64490 : CertTree := (.dual 2 [(1,p 0x44f1ce6122106),(1,p 0x4210)] [])
theorem t64490_ok : checkTreeNode 11 72 9 [3,8,1,0,5,2,0,0,6,4] [] [] t64490 = true := by
  decide +kernel
def t64489 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64489_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,0,6,4] [8] [] t64489 = true := by
  decide +kernel
def t64488 : CertTree := (.branch false t103607 [(1,t103608),(3,t103609),(6,t103610)])
theorem t64488_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,6,8,4] [] [] t64488 = true := by
  dsimp only [t64488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103607_ok,t103608_ok,t103609_ok,t103610_ok]
  decide +kernel
def t64487 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t64487_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,8,6,0,4] [] [] t64487 = true := by
  decide +kernel
def t64486 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t64486_ok : checkTreeNode 11 72 9 [3,0,1,8,5,2,0,6,0,4] [] [] t64486 = true := by
  decide +kernel
def t64485 : CertTree := (.advance 1 3 t103606)
theorem t64485_ok : checkTreeNode 11 72 9 [3,8,1,0,5,2,0,6,0,4] [] [] t64485 = true := by
  dsimp only [t64485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103606_ok]
  decide +kernel
def t64484 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t64484_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,6,0,4] [8] [] t64484 = true := by
  decide +kernel
def t33583 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t33583_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,7,6,5,3] [] [] t33583 = true := by
  decide +kernel
def t33582 : CertTree := (.advance 8 10 t64549)
theorem t33582_ok : checkTreeNode 11 72 8 [4,0,1,0,7,2,0,6,5,3] [] [] t33582 = true := by
  dsimp only [t33582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64549_ok]
  decide +kernel
def t33581 : CertTree := (.conflictDup 2 4 8 10)
theorem t33581_ok : checkTreeNode 11 72 8 [4,0,1,7,0,2,0,6,5,3] [] [] t33581 = true := by
  decide +kernel
def t33580 : CertTree := (.conflictDup 1 3 8 10)
theorem t33580_ok : checkTreeNode 11 72 8 [4,7,1,0,0,2,0,6,5,3] [] [] t33580 = true := by
  decide +kernel
def t33579 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33579_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,0,6,5,3] [7] [] t33579 = true := by
  decide +kernel
def t33578 : CertTree := (.advance 8 10 t64548)
theorem t33578_ok : checkTreeNode 11 72 8 [4,0,1,6,0,2,0,0,5,3] [] [] t33578 = true := by
  dsimp only [t33578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64548_ok]
  decide +kernel
def t33577 : CertTree := (.conflictDup 5 7 8 10)
theorem t33577_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,7,5,6,3] [] [] t33577 = true := by
  decide +kernel
def t33576 : CertTree := (.conflictDup 4 6 8 10)
theorem t33576_ok : checkTreeNode 11 72 8 [4,0,1,0,7,2,0,5,6,3] [] [] t33576 = true := by
  decide +kernel
def t33575 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33575_ok : checkTreeNode 11 72 8 [4,0,1,7,0,2,0,5,6,3] [] [] t33575 = true := by
  decide +kernel
def t33574 : CertTree := (.conflictDup 0 2 7 9)
theorem t33574_ok : checkTreeNode 11 72 8 [4,7,1,0,0,2,0,5,6,3] [] [] t33574 = true := by
  decide +kernel
def t33573 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33573_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,0,5,6,3] [7] [] t33573 = true := by
  decide +kernel
def t33572 : CertTree := (.advance 4 6 t64547)
theorem t33572_ok : checkTreeNode 11 72 8 [4,0,1,0,6,2,0,5,7,3] [] [] t33572 = true := by
  dsimp only [t33572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64547_ok]
  decide +kernel
def t33571 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33571_ok : checkTreeNode 11 72 8 [4,0,1,0,6,2,7,5,0,3] [] [] t33571 = true := by
  decide +kernel
def t33570 : CertTree := (.conflictDup 2 4 4 6)
theorem t33570_ok : checkTreeNode 11 72 8 [4,0,1,7,6,2,0,5,0,3] [] [] t33570 = true := by
  decide +kernel
def t33569 : CertTree := (.conflictDup 1 3 4 6)
theorem t33569_ok : checkTreeNode 11 72 8 [4,7,1,0,6,2,0,5,0,3] [] [] t33569 = true := by
  decide +kernel
def t33568 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33568_ok : checkTreeNode 11 72 8 [4,0,1,0,6,2,0,5,0,3] [7] [] t33568 = true := by
  decide +kernel
def t33567 : CertTree := (.branch false t64542 [(3,t64543),(4,t64544),(6,t64545),(8,t64546)])
theorem t33567_ok : checkTreeNode 11 72 8 [4,6,1,0,0,2,0,5,0,3] [] [] t33567 = true := by
  dsimp only [t33567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64542_ok,t64543_ok,t64544_ok,t64545_ok,t64546_ok]
  decide +kernel
def t33566 : CertTree := (.branch false t64537 [(1,t64538),(3,t64539),(4,t64540),(7,t64541)])
theorem t33566_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,5,0,6,3] [] [] t33566 = true := by
  dsimp only [t33566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64537_ok,t64538_ok,t64539_ok,t64540_ok,t64541_ok]
  decide +kernel
def t33565 : CertTree := (.branch false t64532 [(1,t64533),(3,t64534),(6,t64535),(7,t64536)])
theorem t33565_ok : checkTreeNode 11 72 8 [4,0,1,0,5,2,0,0,6,3] [] [] t33565 = true := by
  dsimp only [t33565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64532_ok,t64533_ok,t64534_ok,t64535_ok,t64536_ok]
  decide +kernel
def t33564 : CertTree := (.branch false t64527 [(1,t64528),(3,t64529),(6,t64530),(8,t64531)])
theorem t33564_ok : checkTreeNode 11 72 8 [4,0,1,0,5,2,0,6,0,3] [] [] t33564 = true := by
  dsimp only [t33564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64527_ok,t64528_ok,t64529_ok,t64530_ok,t64531_ok]
  decide +kernel
def t33563 : CertTree := (.conflictDup 0 3 8 10)
theorem t33563_ok : checkTreeNode 11 72 8 [4,5,1,0,0,2,0,0,7,3] [] [] t33563 = true := by
  decide +kernel
def t33562 : CertTree := (.branch false t64522 [(3,t64523),(4,t64524),(6,t64525),(8,t64526)])
theorem t33562_ok : checkTreeNode 11 72 8 [4,5,1,0,0,2,0,7,0,3] [] [] t33562 = true := by
  dsimp only [t33562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64522_ok,t64523_ok,t64524_ok,t64525_ok,t64526_ok]
  decide +kernel
def t33561 : CertTree := (.conflictDup 0 2 5 7)
theorem t33561_ok : checkTreeNode 11 72 8 [4,5,1,0,0,2,7,0,0,3] [] [] t33561 = true := by
  decide +kernel
def t33560 : CertTree := (.conflictDup 0 2 4 6)
theorem t33560_ok : checkTreeNode 11 72 8 [4,5,1,0,7,2,0,0,0,3] [] [] t33560 = true := by
  decide +kernel
def t33559 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t33559_ok : checkTreeNode 11 72 8 [4,5,1,7,0,2,0,0,0,3] [] [] t33559 = true := by
  decide +kernel
def t33558 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t33558_ok : checkTreeNode 11 72 8 [4,5,1,0,0,2,0,0,0,3] [7] [] t33558 = true := by
  decide +kernel
def t33544 : CertTree := (.conflictDup 5 7 8 10)
theorem t33544_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,6,5,4] [] [] t33544 = true := by
  decide +kernel
def t33543 : CertTree := (.conflictDup 4 6 8 10)
theorem t33543_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,6,5,4] [] [] t33543 = true := by
  decide +kernel
def t33542 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33542_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,6,5,4] [] [] t33542 = true := by
  decide +kernel
def t33541 : CertTree := (.conflictDup 0 3 7 9)
theorem t33541_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,6,5,4] [] [] t33541 = true := by
  decide +kernel
def t33540 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33540_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,6,5,4] [7] [] t33540 = true := by
  decide +kernel
def t33539 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t33539_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,6,7,5,4] [] [] t33539 = true := by
  decide +kernel
def t33538 : CertTree := (.conflictDup 4 6 8 10)
theorem t33538_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,6,0,5,4] [] [] t33538 = true := by
  decide +kernel
def t33537 : CertTree := (.conflictDup 2 4 5 7)
theorem t33537_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,6,0,5,4] [] [] t33537 = true := by
  decide +kernel
def t33536 : CertTree := (.conflictDup 1 3 5 7)
theorem t33536_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,6,0,5,4] [] [] t33536 = true := by
  decide +kernel
def t33535 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33535_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,6,0,5,4] [7] [] t33535 = true := by
  decide +kernel
def t33534 : CertTree := (.advance 4 6 t64514)
theorem t33534_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,7,5,4] [] [] t33534 = true := by
  dsimp only [t33534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64514_ok]
  decide +kernel
def t33533 : CertTree := (.conflictDup 5 7 8 10)
theorem t33533_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,7,0,5,4] [] [] t33533 = true := by
  decide +kernel
def t33532 : CertTree := (.conflictDup 2 4 4 6)
theorem t33532_ok : checkTreeNode 11 72 8 [3,0,1,7,6,2,0,0,5,4] [] [] t33532 = true := by
  decide +kernel
def t33531 : CertTree := (.conflictDup 1 3 4 6)
theorem t33531_ok : checkTreeNode 11 72 8 [3,7,1,0,6,2,0,0,5,4] [] [] t33531 = true := by
  decide +kernel
def t33530 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33530_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,0,5,4] [7] [] t33530 = true := by
  decide +kernel
def t33529 : CertTree := (.branch false t64509 [(1,t64510),(4,t64511),(6,t64512),(7,t64513)])
theorem t33529_ok : checkTreeNode 11 72 8 [3,0,1,6,0,2,0,0,5,4] [] [] t33529 = true := by
  dsimp only [t33529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64509_ok,t64510_ok,t64511_ok,t64512_ok,t64513_ok]
  decide +kernel
def t33528 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t33528_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,5,6,4] [] [] t33528 = true := by
  decide +kernel
def t33527 : CertTree := (.branch false t64505 [(1,t64506),(3,t64507),(6,t64508)])
theorem t33527_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,5,6,4] [] [] t33527 = true := by
  dsimp only [t33527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64505_ok,t64506_ok,t64507_ok,t64508_ok]
  decide +kernel
def t33526 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33526_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,5,6,4] [] [] t33526 = true := by
  decide +kernel
def t33525 : CertTree := (.conflictDup 0 2 8 10)
theorem t33525_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,5,6,4] [] [] t33525 = true := by
  decide +kernel
def t33524 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33524_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,5,6,4] [7] [] t33524 = true := by
  decide +kernel
def t33523 : CertTree := (.advance 4 6 t64504)
theorem t33523_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,5,7,4] [] [] t33523 = true := by
  dsimp only [t33523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64504_ok]
  decide +kernel
def t33522 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33522_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,7,5,0,4] [] [] t33522 = true := by
  decide +kernel
def t33521 : CertTree := (.conflictDup 2 4 4 6)
theorem t33521_ok : checkTreeNode 11 72 8 [3,0,1,7,6,2,0,5,0,4] [] [] t33521 = true := by
  decide +kernel
def t33520 : CertTree := (.conflictDup 1 3 4 6)
theorem t33520_ok : checkTreeNode 11 72 8 [3,7,1,0,6,2,0,5,0,4] [] [] t33520 = true := by
  decide +kernel
def t33519 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33519_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,5,0,4] [7] [] t33519 = true := by
  decide +kernel
def t33518 : CertTree := (.branch false t64499 [(3,t64500),(4,t64501),(6,t64502),(8,t64503)])
theorem t33518_ok : checkTreeNode 11 72 8 [3,6,1,0,0,2,0,5,0,4] [] [] t33518 = true := by
  dsimp only [t33518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64499_ok,t64500_ok,t64501_ok,t64502_ok,t64503_ok]
  decide +kernel
def t33517 : CertTree := (.branch false t64494 [(1,t64495),(3,t64496),(4,t64497),(7,t64498)])
theorem t33517_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,5,0,6,4] [] [] t33517 = true := by
  dsimp only [t33517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64494_ok,t64495_ok,t64496_ok,t64497_ok,t64498_ok]
  decide +kernel
def t33516 : CertTree := (.branch false t64489 [(1,t64490),(3,t64491),(6,t64492),(7,t64493)])
theorem t33516_ok : checkTreeNode 11 72 8 [3,0,1,0,5,2,0,0,6,4] [] [] t33516 = true := by
  dsimp only [t33516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64489_ok,t64490_ok,t64491_ok,t64492_ok,t64493_ok]
  decide +kernel
def t33515 : CertTree := (.branch false t64484 [(1,t64485),(3,t64486),(6,t64487),(8,t64488)])
theorem t33515_ok : checkTreeNode 11 72 8 [3,0,1,0,5,2,0,6,0,4] [] [] t33515 = true := by
  dsimp only [t33515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64484_ok,t64485_ok,t64486_ok,t64487_ok,t64488_ok]
  decide +kernel
def t14671 : CertTree := (.branch false t33579 [(1,t33580),(3,t33581),(4,t33582),(6,t33583)])
theorem t14671_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,6,5,3] [] [] t14671 = true := by
  dsimp only [t14671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33579_ok,t33580_ok,t33581_ok,t33582_ok,t33583_ok]
  decide +kernel
def t14670 : CertTree := (.conflictDup 5 7 8 10)
theorem t14670_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,6,0,5,3] [] [] t14670 = true := by
  decide +kernel
def t14669 : CertTree := (.conflictDup 4 6 8 10)
theorem t14669_ok : checkTreeNode 11 72 7 [4,0,1,0,6,2,0,0,5,3] [] [] t14669 = true := by
  decide +kernel
def t14668 : CertTree := (.advance 2 4 t33578)
theorem t14668_ok : checkTreeNode 11 72 7 [4,0,1,6,0,2,0,0,5,3] [] [] t14668 = true := by
  dsimp only [t14668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33578_ok]
  decide +kernel
def t14667 : CertTree := (.dual 10000 [(2857,p 0x2a78e730d24420c2104),(1429,p 0x44f1ce61a2108),(1428,p 0x739c294a)] [])
theorem t14667_ok : checkTreeNode 11 72 7 [4,6,1,0,0,2,0,0,5,3] [] [] t14667 = true := by
  decide +kernel
def t14666 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14666_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,0,5,3] [6] [] t14666 = true := by
  decide +kernel
def t14665 : CertTree := (.branch false t33573 [(1,t33574),(3,t33575),(4,t33576),(6,t33577)])
theorem t14665_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,5,6,3] [] [] t14665 = true := by
  dsimp only [t14665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33573_ok,t33574_ok,t33575_ok,t33576_ok,t33577_ok]
  decide +kernel
def t14664 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14664_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,6,5,0,3] [] [] t14664 = true := by
  decide +kernel
def t14663 : CertTree := (.branch false t33568 [(1,t33569),(3,t33570),(6,t33571),(8,t33572)])
theorem t14663_ok : checkTreeNode 11 72 7 [4,0,1,0,6,2,0,5,0,3] [] [] t14663 = true := by
  dsimp only [t14663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33568_ok,t33569_ok,t33570_ok,t33571_ok,t33572_ok]
  decide +kernel
def t14662 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14662_ok : checkTreeNode 11 72 7 [4,0,1,6,0,2,0,5,0,3] [] [] t14662 = true := by
  decide +kernel
def t14661 : CertTree := (.advance 1 3 t33567)
theorem t14661_ok : checkTreeNode 11 72 7 [4,6,1,0,0,2,0,5,0,3] [] [] t14661 = true := by
  dsimp only [t14661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33567_ok]
  decide +kernel
def t14660 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14660_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,5,0,3] [6] [] t14660 = true := by
  decide +kernel
def t14659 : CertTree := (.advance 5 7 t33566)
theorem t14659_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,5,0,6,3] [] [] t14659 = true := by
  dsimp only [t14659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33566_ok]
  decide +kernel
def t14658 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14658_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,5,6,0,3] [] [] t14658 = true := by
  decide +kernel
def t14657 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14657_ok : checkTreeNode 11 72 7 [4,0,1,0,6,2,5,0,0,3] [] [] t14657 = true := by
  decide +kernel
def t14656 : CertTree := (.conflictDup 2 4 5 7)
theorem t14656_ok : checkTreeNode 11 72 7 [4,0,1,6,0,2,5,0,0,3] [] [] t14656 = true := by
  decide +kernel
def t14655 : CertTree := (.conflictDup 1 3 5 7)
theorem t14655_ok : checkTreeNode 11 72 7 [4,6,1,0,0,2,5,0,0,3] [] [] t14655 = true := by
  decide +kernel
def t14654 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14654_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,5,0,0,3] [6] [] t14654 = true := by
  decide +kernel
def t14653 : CertTree := (.advance 4 6 t33565)
theorem t14653_ok : checkTreeNode 11 72 7 [4,0,1,0,5,2,0,0,6,3] [] [] t14653 = true := by
  dsimp only [t14653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33565_ok]
  decide +kernel
def t14652 : CertTree := (.advance 4 6 t33564)
theorem t14652_ok : checkTreeNode 11 72 7 [4,0,1,0,5,2,0,6,0,3] [] [] t14652 = true := by
  dsimp only [t14652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33564_ok]
  decide +kernel
def t14651 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14651_ok : checkTreeNode 11 72 7 [4,0,1,0,5,2,6,0,0,3] [] [] t14651 = true := by
  decide +kernel
def t14650 : CertTree := (.conflictDup 2 4 4 6)
theorem t14650_ok : checkTreeNode 11 72 7 [4,0,1,6,5,2,0,0,0,3] [] [] t14650 = true := by
  decide +kernel
def t14649 : CertTree := (.conflictDup 1 3 4 6)
theorem t14649_ok : checkTreeNode 11 72 7 [4,6,1,0,5,2,0,0,0,3] [] [] t14649 = true := by
  decide +kernel
def t14648 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14648_ok : checkTreeNode 11 72 7 [4,0,1,0,5,2,0,0,0,3] [6] [] t14648 = true := by
  decide +kernel
def t14647 : CertTree := (.branch false t33558 [(3,t33559),(4,t33560),(6,t33561),(7,t33562),(8,t33563)])
theorem t14647_ok : checkTreeNode 11 72 7 [4,5,1,0,0,2,0,0,0,3] [] [] t14647 = true := by
  dsimp only [t14647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33558_ok,t33559_ok,t33560_ok,t33561_ok,t33562_ok,t33563_ok]
  decide +kernel
def t14622 : CertTree := (.branch false t33540 [(1,t33541),(3,t33542),(4,t33543),(6,t33544)])
theorem t14622_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,6,5,4] [] [] t14622 = true := by
  dsimp only [t14622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33540_ok,t33541_ok,t33542_ok,t33543_ok,t33544_ok]
  decide +kernel
def t14621 : CertTree := (.branch false t33535 [(1,t33536),(3,t33537),(4,t33538),(7,t33539)])
theorem t14621_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,0,5,4] [] [] t14621 = true := by
  dsimp only [t14621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33535_ok,t33536_ok,t33537_ok,t33538_ok,t33539_ok]
  decide +kernel
def t14620 : CertTree := (.branch false t33530 [(1,t33531),(3,t33532),(6,t33533),(7,t33534)])
theorem t14620_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,0,5,4] [] [] t14620 = true := by
  dsimp only [t14620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33530_ok,t33531_ok,t33532_ok,t33533_ok,t33534_ok]
  decide +kernel
def t14619 : CertTree := (.advance 2 4 t33529)
theorem t14619_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,0,5,4] [] [] t14619 = true := by
  dsimp only [t14619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33529_ok]
  decide +kernel
def t14618 : CertTree := (.conflictDup 0 2 8 10)
theorem t14618_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,0,5,4] [] [] t14618 = true := by
  decide +kernel
def t14617 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14617_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,0,5,4] [6] [] t14617 = true := by
  decide +kernel
def t14616 : CertTree := (.branch false t33524 [(1,t33525),(3,t33526),(4,t33527),(6,t33528)])
theorem t14616_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,5,6,4] [] [] t14616 = true := by
  dsimp only [t14616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33524_ok,t33525_ok,t33526_ok,t33527_ok,t33528_ok]
  decide +kernel
def t14615 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14615_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,5,0,4] [] [] t14615 = true := by
  decide +kernel
def t14614 : CertTree := (.branch false t33519 [(1,t33520),(3,t33521),(6,t33522),(8,t33523)])
theorem t14614_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,5,0,4] [] [] t14614 = true := by
  dsimp only [t14614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33519_ok,t33520_ok,t33521_ok,t33522_ok,t33523_ok]
  decide +kernel
def t14613 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14613_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,5,0,4] [] [] t14613 = true := by
  decide +kernel
def t14612 : CertTree := (.advance 1 3 t33518)
theorem t14612_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,5,0,4] [] [] t14612 = true := by
  dsimp only [t14612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33518_ok]
  decide +kernel
def t14611 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14611_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,5,0,4] [6] [] t14611 = true := by
  decide +kernel
def t14610 : CertTree := (.advance 5 7 t33517)
theorem t14610_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,0,6,4] [] [] t14610 = true := by
  dsimp only [t14610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33517_ok]
  decide +kernel
def t14609 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14609_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,6,0,4] [] [] t14609 = true := by
  decide +kernel
def t14608 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14608_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,5,0,0,4] [] [] t14608 = true := by
  decide +kernel
def t14607 : CertTree := (.conflictDup 2 4 5 7)
theorem t14607_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,5,0,0,4] [] [] t14607 = true := by
  decide +kernel
def t14606 : CertTree := (.conflictDup 1 3 5 7)
theorem t14606_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,5,0,0,4] [] [] t14606 = true := by
  decide +kernel
def t14605 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14605_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,0,0,4] [6] [] t14605 = true := by
  decide +kernel
def t14604 : CertTree := (.advance 4 6 t33516)
theorem t14604_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,0,6,4] [] [] t14604 = true := by
  dsimp only [t14604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33516_ok]
  decide +kernel
def t14603 : CertTree := (.advance 4 6 t33515)
theorem t14603_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,6,0,4] [] [] t14603 = true := by
  dsimp only [t14603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33515_ok]
  decide +kernel
def t14602 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14602_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,6,0,0,4] [] [] t14602 = true := by
  decide +kernel
def t14601 : CertTree := (.conflictDup 2 4 4 6)
theorem t14601_ok : checkTreeNode 11 72 7 [3,0,1,6,5,2,0,0,0,4] [] [] t14601 = true := by
  decide +kernel
def t14600 : CertTree := (.conflictDup 1 3 4 6)
theorem t14600_ok : checkTreeNode 11 72 7 [3,6,1,0,5,2,0,0,0,4] [] [] t14600 = true := by
  decide +kernel
def t14599 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14599_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,0,0,4] [6] [] t14599 = true := by
  decide +kernel
def t4878 : CertTree := (.branch false t14666 [(1,t14667),(3,t14668),(4,t14669),(6,t14670),(7,t14671)])
theorem t4878_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,0,5,3] [] [] t4878 = true := by
  dsimp only [t4878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14666_ok,t14667_ok,t14668_ok,t14669_ok,t14670_ok,t14671_ok]
  decide +kernel
def t4877 : CertTree := (.branch false t14660 [(1,t14661),(3,t14662),(4,t14663),(6,t14664),(8,t14665)])
theorem t4877_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,5,0,3] [] [] t4877 = true := by
  dsimp only [t4877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14660_ok,t14661_ok,t14662_ok,t14663_ok,t14664_ok,t14665_ok]
  decide +kernel
def t4876 : CertTree := (.branch false t14654 [(1,t14655),(3,t14656),(4,t14657),(7,t14658),(8,t14659)])
theorem t4876_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,5,0,0,3] [] [] t4876 = true := by
  dsimp only [t4876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14654_ok,t14655_ok,t14656_ok,t14657_ok,t14658_ok,t14659_ok]
  decide +kernel
def t4875 : CertTree := (.branch false t14648 [(1,t14649),(3,t14650),(6,t14651),(7,t14652),(8,t14653)])
theorem t4875_ok : checkTreeNode 11 72 6 [4,0,1,0,5,2,0,0,0,3] [] [] t4875 = true := by
  dsimp only [t4875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14648_ok,t14649_ok,t14650_ok,t14651_ok,t14652_ok,t14653_ok]
  decide +kernel
def t4874 : CertTree := (.dual 9998 [(769,p 0x1555524e61e314818a3122082),(769,p 0x1555120e61a314818a3122082),(385,p 0x52523c73981884)] [])
theorem t4874_ok : checkTreeNode 11 72 6 [4,0,1,5,0,2,0,0,0,3] [] [] t4874 = true := by
  decide +kernel
def t4873 : CertTree := (.advance 1 3 t14647)
theorem t4873_ok : checkTreeNode 11 72 6 [4,5,1,0,0,2,0,0,0,3] [] [] t4873 = true := by
  dsimp only [t4873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14647_ok]
  decide +kernel
def t4872 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t4872_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,0,0,3] [5] [] t4872 = true := by
  decide +kernel
def t4843 : CertTree := (.branch false t14617 [(1,t14618),(3,t14619),(4,t14620),(6,t14621),(7,t14622)])
theorem t4843_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,0,5,4] [] [] t4843 = true := by
  dsimp only [t4843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14617_ok,t14618_ok,t14619_ok,t14620_ok,t14621_ok,t14622_ok]
  decide +kernel
def t4842 : CertTree := (.branch false t14611 [(1,t14612),(3,t14613),(4,t14614),(6,t14615),(8,t14616)])
theorem t4842_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,5,0,4] [] [] t4842 = true := by
  dsimp only [t4842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14611_ok,t14612_ok,t14613_ok,t14614_ok,t14615_ok,t14616_ok]
  decide +kernel
def t4841 : CertTree := (.branch false t14605 [(1,t14606),(3,t14607),(4,t14608),(7,t14609),(8,t14610)])
theorem t4841_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,5,0,0,4] [] [] t4841 = true := by
  dsimp only [t4841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14605_ok,t14606_ok,t14607_ok,t14608_ok,t14609_ok,t14610_ok]
  decide +kernel
def t4840 : CertTree := (.branch false t14599 [(1,t14600),(3,t14601),(6,t14602),(7,t14603),(8,t14604)])
theorem t4840_ok : checkTreeNode 11 72 6 [3,0,1,0,5,2,0,0,0,4] [] [] t4840 = true := by
  dsimp only [t4840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14599_ok,t14600_ok,t14601_ok,t14602_ok,t14603_ok,t14604_ok]
  decide +kernel
def t4839 : CertTree := (.dual 10002 [(294,p 0x1555528e61e314818a3122082),(882,p 0x1555320e61e314818a3122082),(295,p 0x1555320e61a314818a3122082),(294,p 0x1544f1ce60e1882)] [])
theorem t4839_ok : checkTreeNode 11 72 6 [3,0,1,5,0,2,0,0,0,4] [] [] t4839 = true := by
  decide +kernel
def t4838 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t4838_ok : checkTreeNode 11 72 6 [3,5,1,0,0,2,0,0,0,4] [] [] t4838 = true := by
  decide +kernel
def t4837 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t4837_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,0,0,4] [5] [] t4837 = true := by
  decide +kernel
def t1249 : CertTree := (.branch false t4872 [(1,t4873),(3,t4874),(4,t4875),(6,t4876),(7,t4877),(8,t4878)])
theorem t1249_ok : checkTreeNode 11 72 5 [4,0,1,0,0,2,0,0,0,3] [] [] t1249 = true := by
  dsimp only [t1249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4872_ok,t4873_ok,t4874_ok,t4875_ok,t4876_ok,t4877_ok,t4878_ok]
  decide +kernel
def t1248 : CertTree := (.dual 30 [(1,p 0x55554a39889e31062cb),(2,p 0x55554839879a2906249),(2,p 0x1554f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t1248_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,0,0,3] [4] [] t1248 = true := by
  decide +kernel
def t1231 : CertTree := (.branch false t4837 [(1,t4838),(3,t4839),(4,t4840),(6,t4841),(7,t4842),(8,t4843)])
theorem t1231_ok : checkTreeNode 11 72 5 [3,0,1,0,0,2,0,0,0,4] [] [] t1231 = true := by
  dsimp only [t1231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4837_ok,t4838_ok,t4839_ok,t4840_ok,t4841_ok,t4842_ok,t4843_ok]
  decide +kernel
end Pure11L72
