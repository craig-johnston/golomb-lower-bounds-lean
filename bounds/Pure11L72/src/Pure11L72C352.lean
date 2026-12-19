import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229785 : CertTree := (.conflictDup 2 4 7 10)
theorem t229785_ok : checkTreeNode 11 72 17 [3,4,13,11,1,9,5,16,2,6] [] [] t229785 = true := by
  decide +kernel
def t229784 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229784_ok : checkTreeNode 11 72 17 [3,4,13,11,1,9,5,0,2,6] [16] [] t229784 = true := by
  decide +kernel
def t228373 : CertTree := (.branch false t229784 [(7,t229785)])
theorem t228373_ok : checkTreeNode 11 72 16 [3,4,13,11,1,9,5,0,2,6] [] [] t228373 = true := by
  dsimp only [t228373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229784_ok,t229785_ok]
  decide +kernel
def t225554 : CertTree := (.advance 4 7 t228373)
theorem t225554_ok : checkTreeNode 11 72 15 [3,4,13,11,1,9,5,0,2,6] [] [] t225554 = true := by
  dsimp only [t225554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228373_ok]
  decide +kernel
def t219760 : CertTree := (.conflictDup 3 6 7 10)
theorem t219760_ok : checkTreeNode 11 72 14 [3,4,0,11,1,9,5,13,2,6] [] [] t219760 = true := by
  decide +kernel
def t219759 : CertTree := (.advance 5 7 t225554)
theorem t219759_ok : checkTreeNode 11 72 14 [3,4,13,11,1,9,5,0,2,6] [] [] t219759 = true := by
  dsimp only [t219759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225554_ok]
  decide +kernel
def t219758 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219758_ok : checkTreeNode 11 72 14 [3,4,0,11,1,9,5,0,2,6] [13] [] t219758 = true := by
  decide +kernel
def t219757 : CertTree := (.conflictDup 3 6 7 10)
theorem t219757_ok : checkTreeNode 11 72 14 [3,4,0,9,1,11,5,13,2,6] [] [] t219757 = true := by
  decide +kernel
def t219756 : CertTree := (.conflictDup 1 3 4 7)
theorem t219756_ok : checkTreeNode 11 72 14 [3,4,13,9,1,11,5,0,2,6] [] [] t219756 = true := by
  decide +kernel
def t219755 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219755_ok : checkTreeNode 11 72 14 [3,4,0,9,1,11,5,0,2,6] [13] [] t219755 = true := by
  decide +kernel
def t206727 : CertTree := (.branch false t219758 [(2,t219759),(7,t219760)])
theorem t206727_ok : checkTreeNode 11 72 13 [3,4,0,11,1,9,5,0,2,6] [] [] t206727 = true := by
  dsimp only [t206727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219758_ok,t219759_ok,t219760_ok]
  decide +kernel
def t206726 : CertTree := (.conflictDup 4 6 7 9)
theorem t206726_ok : checkTreeNode 11 72 13 [3,4,0,9,1,12,5,11,2,6] [] [] t206726 = true := by
  decide +kernel
def t206725 : CertTree := (.conflictDup 0 3 7 10)
theorem t206725_ok : checkTreeNode 11 72 13 [3,4,12,9,1,0,5,11,2,6] [] [] t206725 = true := by
  decide +kernel
def t206724 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206724_ok : checkTreeNode 11 72 13 [3,4,0,9,1,0,5,11,2,6] [12] [] t206724 = true := by
  decide +kernel
def t206723 : CertTree := (.branch false t219755 [(2,t219756),(7,t219757)])
theorem t206723_ok : checkTreeNode 11 72 13 [3,4,0,9,1,11,5,0,2,6] [] [] t206723 = true := by
  dsimp only [t206723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219755_ok,t219756_ok,t219757_ok]
  decide +kernel
def t206722 : CertTree := (.conflictDup 2 4 7 10)
theorem t206722_ok : checkTreeNode 11 72 13 [3,4,11,9,1,0,5,12,2,6] [] [] t206722 = true := by
  decide +kernel
def t206721 : CertTree := (.conflictDup 0 3 4 7)
theorem t206721_ok : checkTreeNode 11 72 13 [3,4,11,9,1,12,5,0,2,6] [] [] t206721 = true := by
  decide +kernel
def t206720 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206720_ok : checkTreeNode 11 72 13 [3,4,11,9,1,0,5,0,2,6] [12] [] t206720 = true := by
  decide +kernel
def t182085 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t182085_ok : checkTreeNode 11 72 12 [3,4,0,0,1,9,5,11,2,6] [] [] t182085 = true := by
  decide +kernel
def t182084 : CertTree := (.advance 3 5 t206727)
theorem t182084_ok : checkTreeNode 11 72 12 [3,4,0,11,1,9,5,0,2,6] [] [] t182084 = true := by
  dsimp only [t182084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206727_ok]
  decide +kernel
def t182083 : CertTree := (.conflictDup 1 3 4 7)
theorem t182083_ok : checkTreeNode 11 72 12 [3,4,11,0,1,9,5,0,2,6] [] [] t182083 = true := by
  decide +kernel
def t182082 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182082_ok : checkTreeNode 11 72 12 [3,4,0,0,1,9,5,0,2,6] [11] [] t182082 = true := by
  decide +kernel
def t182081 : CertTree := (.branch false t206724 [(2,t206725),(5,t206726)])
theorem t182081_ok : checkTreeNode 11 72 12 [3,4,0,9,1,0,5,11,2,6] [] [] t182081 = true := by
  dsimp only [t182081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206724_ok,t206725_ok,t206726_ok]
  decide +kernel
def t182080 : CertTree := (.advance 4 6 t206723)
theorem t182080_ok : checkTreeNode 11 72 12 [3,4,0,9,1,11,5,0,2,6] [] [] t182080 = true := by
  dsimp only [t182080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206723_ok]
  decide +kernel
def t182079 : CertTree := (.branch false t206720 [(5,t206721),(7,t206722)])
theorem t182079_ok : checkTreeNode 11 72 12 [3,4,11,9,1,0,5,0,2,6] [] [] t182079 = true := by
  dsimp only [t182079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206720_ok,t206721_ok,t206722_ok]
  decide +kernel
def t182078 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182078_ok : checkTreeNode 11 72 12 [3,4,0,9,1,0,5,0,2,6] [11] [] t182078 = true := by
  decide +kernel
def t182077 : CertTree := (.conflictDup 4 6 7 9)
theorem t182077_ok : checkTreeNode 11 72 12 [3,4,9,0,1,11,5,10,2,6] [] [] t182077 = true := by
  decide +kernel
def t182076 : CertTree := (.conflictDup 3 5 7 9)
theorem t182076_ok : checkTreeNode 11 72 12 [3,4,9,11,1,0,5,10,2,6] [] [] t182076 = true := by
  decide +kernel
def t182075 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t182075_ok : checkTreeNode 11 72 12 [3,4,9,0,1,0,5,10,2,6] [11] [] t182075 = true := by
  decide +kernel
def t182074 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t182074_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,6,11,2,8] [] [] t182074 = true := by
  decide +kernel
def t182073 : CertTree := (.conflictDup 0 3 4 6)
theorem t182073_ok : checkTreeNode 11 72 12 [3,4,5,0,1,11,6,0,2,8] [] [] t182073 = true := by
  decide +kernel
def t182072 : CertTree := (.conflictDup 0 3 3 5)
theorem t182072_ok : checkTreeNode 11 72 12 [3,4,5,11,1,0,6,0,2,8] [] [] t182072 = true := by
  decide +kernel
def t182071 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182071_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,6,0,2,8] [11] [] t182071 = true := by
  decide +kernel
def t148915 : CertTree := (.conflictDup 4 6 7 9)
theorem t148915_ok : checkTreeNode 11 72 11 [3,4,0,0,1,10,5,9,2,6] [] [] t148915 = true := by
  decide +kernel
def t148914 : CertTree := (.conflictDup 3 5 7 9)
theorem t148914_ok : checkTreeNode 11 72 11 [3,4,0,10,1,0,5,9,2,6] [] [] t148914 = true := by
  decide +kernel
def t148913 : CertTree := (.conflictDup 0 3 7 10)
theorem t148913_ok : checkTreeNode 11 72 11 [3,4,10,0,1,0,5,9,2,6] [] [] t148913 = true := by
  decide +kernel
def t148912 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148912_ok : checkTreeNode 11 72 11 [3,4,0,0,1,0,5,9,2,6] [10] [] t148912 = true := by
  decide +kernel
def t148911 : CertTree := (.branch false t182082 [(2,t182083),(3,t182084),(7,t182085)])
theorem t148911_ok : checkTreeNode 11 72 11 [3,4,0,0,1,9,5,0,2,6] [] [] t148911 = true := by
  dsimp only [t148911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182082_ok,t182083_ok,t182084_ok,t182085_ok]
  decide +kernel
def t148910 : CertTree := (.branch false t182078 [(2,t182079),(5,t182080),(7,t182081)])
theorem t148910_ok : checkTreeNode 11 72 11 [3,4,0,9,1,0,5,0,2,6] [] [] t148910 = true := by
  dsimp only [t148910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182078_ok,t182079_ok,t182080_ok,t182081_ok]
  decide +kernel
def t148909 : CertTree := (.branch false t182075 [(3,t182076),(5,t182077)])
theorem t148909_ok : checkTreeNode 11 72 11 [3,4,9,0,1,0,5,10,2,6] [] [] t148909 = true := by
  dsimp only [t148909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182075_ok,t182076_ok,t182077_ok]
  decide +kernel
def t148908 : CertTree := (.conflictDup 0 3 4 7)
theorem t148908_ok : checkTreeNode 11 72 11 [3,4,9,0,1,10,5,0,2,6] [] [] t148908 = true := by
  decide +kernel
def t148907 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148907_ok : checkTreeNode 11 72 11 [3,4,9,10,1,0,5,0,2,6] [] [] t148907 = true := by
  decide +kernel
def t148906 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148906_ok : checkTreeNode 11 72 11 [3,4,9,0,1,0,5,0,2,6] [10] [] t148906 = true := by
  decide +kernel
def t148905 : CertTree := (.branch false t182071 [(3,t182072),(5,t182073),(7,t182074)])
theorem t148905_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,6,0,2,8] [] [] t148905 = true := by
  dsimp only [t148905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182071_ok,t182072_ok,t182073_ok,t182074_ok]
  decide +kernel
def t148904 : CertTree := (.conflictDup 0 3 7 10)
theorem t148904_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,0,2,10,3] [] [] t148904 = true := by
  decide +kernel
def t148903 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t148903_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,10,2,0,3] [] [] t148903 = true := by
  decide +kernel
def t148902 : CertTree := (.conflictDup 0 2 3 5)
theorem t148902_ok : checkTreeNode 11 72 11 [6,5,4,10,1,7,0,2,0,3] [] [] t148902 = true := by
  decide +kernel
def t148901 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148901_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,0,2,0,3] [10] [] t148901 = true := by
  decide +kernel
def t109694 : CertTree := (.branch false t148912 [(2,t148913),(3,t148914),(5,t148915)])
theorem t109694_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,5,9,2,6] [] [] t109694 = true := by
  dsimp only [t109694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148912_ok,t148913_ok,t148914_ok,t148915_ok]
  decide +kernel
def t109693 : CertTree := (.advance 4 6 t148911)
theorem t109693_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,5,0,2,6] [] [] t109693 = true := by
  dsimp only [t109693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148911_ok]
  decide +kernel
def t109692 : CertTree := (.advance 3 5 t148910)
theorem t109692_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,5,0,2,6] [] [] t109692 = true := by
  dsimp only [t109692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148910_ok]
  decide +kernel
def t109691 : CertTree := (.branch false t148906 [(3,t148907),(5,t148908),(7,t148909)])
theorem t109691_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,5,0,2,6] [] [] t109691 = true := by
  dsimp only [t109691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148906_ok,t148907_ok,t148908_ok,t148909_ok]
  decide +kernel
def t109690 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109690_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,5,0,2,6] [9] [] t109690 = true := by
  decide +kernel
def t109689 : CertTree := (.dual 13 [(1,p 0x1528e614728f34618830c2),(1,p 0x18c6)] [])
theorem t109689_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,9,2,8] [] [] t109689 = true := by
  decide +kernel
def t109688 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t109688_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,9,0,2,8] [] [] t109688 = true := by
  decide +kernel
def t109687 : CertTree := (.conflictDup 3 5 8 10)
theorem t109687_ok : checkTreeNode 11 72 10 [3,4,0,9,1,5,0,0,2,8] [] [] t109687 = true := by
  decide +kernel
def t109686 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t109686_ok : checkTreeNode 11 72 10 [3,4,9,0,1,5,0,0,2,8] [] [] t109686 = true := by
  decide +kernel
def t109685 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109685_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,0,2,8] [9] [] t109685 = true := by
  decide +kernel
def t109684 : CertTree := (.advance 8 10 t148905)
theorem t109684_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,6,0,2,8] [] [] t109684 = true := by
  dsimp only [t109684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148905_ok]
  decide +kernel
def t109683 : CertTree := (.branch false t148901 [(3,t148902),(6,t148903),(8,t148904)])
theorem t109683_ok : checkTreeNode 11 72 10 [6,5,4,0,1,7,0,2,0,3] [] [] t109683 = true := by
  dsimp only [t109683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148901_ok,t148902_ok,t148903_ok,t148904_ok]
  decide +kernel
def t109682 : CertTree := (.conflictDup 6 8 8 10)
theorem t109682_ok : checkTreeNode 11 72 10 [5,0,4,0,1,6,9,2,8,3] [] [] t109682 = true := by
  decide +kernel
def t109681 : CertTree := (.conflictDup 2 4 7 10)
theorem t109681_ok : checkTreeNode 11 72 10 [5,0,4,9,1,6,0,2,8,3] [] [] t109681 = true := by
  decide +kernel
def t109680 : CertTree := (.conflictDup 1 3 7 10)
theorem t109680_ok : checkTreeNode 11 72 10 [5,9,4,0,1,6,0,2,8,3] [] [] t109680 = true := by
  decide +kernel
def t109679 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109679_ok : checkTreeNode 11 72 10 [5,0,4,0,1,6,0,2,8,3] [9] [] t109679 = true := by
  decide +kernel
def t109678 : CertTree := (.conflictDup 1 3 8 10)
theorem t109678_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,0,2,9,3] [] [] t109678 = true := by
  decide +kernel
def t109677 : CertTree := (.conflictDup 0 3 5 8)
theorem t109677_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,9,2,0,3] [] [] t109677 = true := by
  decide +kernel
def t109676 : CertTree := (.conflictDup 0 2 2 4)
theorem t109676_ok : checkTreeNode 11 72 10 [5,8,4,9,1,6,0,2,0,3] [] [] t109676 = true := by
  decide +kernel
def t109675 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109675_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,0,2,0,3] [9] [] t109675 = true := by
  decide +kernel
def t109674 : CertTree := (.conflictDup 0 2 7 9)
theorem t109674_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,0,2,9,3] [] [] t109674 = true := by
  decide +kernel
def t109673 : CertTree := (.conflictDup 0 2 6 8)
theorem t109673_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,9,2,0,3] [] [] t109673 = true := by
  decide +kernel
def t109672 : CertTree := (.conflictDup 1 3 3 5)
theorem t109672_ok : checkTreeNode 11 72 10 [5,6,4,9,1,7,0,2,0,3] [] [] t109672 = true := by
  decide +kernel
def t109671 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109671_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,0,2,0,3] [9] [] t109671 = true := by
  decide +kernel
def t70136 : CertTree := (.branch false t109690 [(2,t109691),(3,t109692),(5,t109693),(7,t109694)])
theorem t70136_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,5,0,2,6] [] [] t70136 = true := by
  dsimp only [t70136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109690_ok,t109691_ok,t109692_ok,t109693_ok,t109694_ok]
  decide +kernel
def t70135 : CertTree := (.conflictDup 1 3 8 10)
theorem t70135_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,0,2,8] [] [] t70135 = true := by
  decide +kernel
def t70134 : CertTree := (.conflictDup 1 3 7 9)
theorem t70134_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,8,2,0] [] [] t70134 = true := by
  decide +kernel
def t70133 : CertTree := (.conflictDup 0 3 5 7)
theorem t70133_ok : checkTreeNode 11 72 9 [3,4,6,0,1,8,5,0,2,0] [] [] t70133 = true := by
  decide +kernel
def t70132 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t70132_ok : checkTreeNode 11 72 9 [3,4,6,8,1,0,5,0,2,0] [] [] t70132 = true := by
  decide +kernel
def t70131 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t70131_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,0,2,0] [8] [] t70131 = true := by
  decide +kernel
def t70130 : CertTree := (.branch false t109685 [(2,t109686),(3,t109687),(6,t109688),(7,t109689)])
theorem t70130_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,0,2,8] [] [] t70130 = true := by
  dsimp only [t70130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109685_ok,t109686_ok,t109687_ok,t109688_ok,t109689_ok]
  decide +kernel
def t70129 : CertTree := (.dual 9997 [(571,p 0x15294914a41528e614728f34618830c2),(858,p 0x15294914a40f1ce60e728d1c318818c2),(285,p 0x1529490e18c4),(3143,p 0x5294)] [])
theorem t70129_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,8,2,0] [] [] t70129 = true := by
  decide +kernel
def t70128 : CertTree := (.dual 10006 [(556,p 0x1529492a520e290614829134618830c2),(555,p 0x54a524990838b1c318818c2),(556,p 0x15294912840b1c318818c2)] [])
theorem t70128_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,8,0,2,0] [] [] t70128 = true := by
  decide +kernel
def t70127 : CertTree := (.dual 9997 [(571,p 0x1529492aa94730a39439c834618830c2),(858,p 0xa94a4953c739839ca1c318818c2),(285,p 0x2a529221080e18c4),(286,p 0xa5284210),(2857,p 0x5294)] [])
theorem t70127_ok : checkTreeNode 11 72 9 [3,4,0,8,1,5,0,0,2,0] [] [] t70127 = true := by
  decide +kernel
def t70126 : CertTree := (.dual 9997 [(370,p 0x1529492aa92730939478c41862083102),(1111,p 0x1529492688e73073942908),(1482,p 0x2a52924c739c2908)] [])
theorem t70126_ok : checkTreeNode 11 72 9 [3,4,8,0,1,5,0,0,2,0] [] [] t70126 = true := by
  decide +kernel
def t70125 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t70125_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,0,2,0] [8] [] t70125 = true := by
  decide +kernel
def t70124 : CertTree := (.advance 1 3 t109684)
theorem t70124_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,0,2,8] [] [] t70124 = true := by
  dsimp only [t70124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109684_ok]
  decide +kernel
def t70123 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t70123_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,8,2,0] [] [] t70123 = true := by
  decide +kernel
def t70122 : CertTree := (.conflictDup 1 3 4 6)
theorem t70122_ok : checkTreeNode 11 72 9 [3,4,5,0,1,8,6,0,2,0] [] [] t70122 = true := by
  decide +kernel
def t70121 : CertTree := (.conflictDup 1 3 3 5)
theorem t70121_ok : checkTreeNode 11 72 9 [3,4,5,8,1,0,6,0,2,0] [] [] t70121 = true := by
  decide +kernel
def t70120 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t70120_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,0,2,0] [8] [] t70120 = true := by
  decide +kernel
def t70119 : CertTree := (.advance 1 3 t109683)
theorem t70119_ok : checkTreeNode 11 72 9 [6,5,4,0,1,7,0,2,0,3] [] [] t70119 = true := by
  dsimp only [t70119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109683_ok]
  decide +kernel
def t70118 : CertTree := (.branch false t109679 [(1,t109680),(3,t109681),(6,t109682)])
theorem t70118_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,0,2,8,3] [] [] t70118 = true := by
  dsimp only [t70118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109679_ok,t109680_ok,t109681_ok,t109682_ok]
  decide +kernel
def t70117 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70117_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,8,2,0,3] [] [] t70117 = true := by
  decide +kernel
def t70116 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70116_ok : checkTreeNode 11 72 9 [5,0,4,8,1,6,0,2,0,3] [] [] t70116 = true := by
  decide +kernel
def t70115 : CertTree := (.branch false t109675 [(3,t109676),(6,t109677),(8,t109678)])
theorem t70115_ok : checkTreeNode 11 72 9 [5,8,4,0,1,6,0,2,0,3] [] [] t70115 = true := by
  dsimp only [t70115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109675_ok,t109676_ok,t109677_ok,t109678_ok]
  decide +kernel
def t70114 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70114_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,0,2,0,3] [8] [] t70114 = true := by
  decide +kernel
def t70113 : CertTree := (.branch false t109671 [(3,t109672),(6,t109673),(8,t109674)])
theorem t70113_ok : checkTreeNode 11 72 9 [5,6,4,0,1,7,0,2,0,3] [] [] t70113 = true := by
  dsimp only [t70113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109671_ok,t109672_ok,t109673_ok,t109674_ok]
  decide +kernel
def t38364 : CertTree := (.advance 8 10 t70136)
theorem t38364_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,5,0,2,6] [] [] t38364 = true := by
  dsimp only [t38364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70136_ok]
  decide +kernel
def t38363 : CertTree := (.branch false t70131 [(3,t70132),(5,t70133),(7,t70134),(9,t70135)])
theorem t38363_ok : checkTreeNode 11 72 8 [3,4,6,0,1,0,5,0,2,0] [] [] t38363 = true := by
  dsimp only [t38363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70131_ok,t70132_ok,t70133_ok,t70134_ok,t70135_ok]
  decide +kernel
def t38362 : CertTree := (.branch false t70125 [(2,t70126),(3,t70127),(6,t70128),(7,t70129),(9,t70130)])
theorem t38362_ok : checkTreeNode 11 72 8 [3,4,0,0,1,5,0,0,2,0] [] [] t38362 = true := by
  dsimp only [t38362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70125_ok,t70126_ok,t70127_ok,t70128_ok,t70129_ok,t70130_ok]
  decide +kernel
def t38361 : CertTree := (.branch false t70120 [(3,t70121),(5,t70122),(7,t70123),(9,t70124)])
theorem t38361_ok : checkTreeNode 11 72 8 [3,4,5,0,1,0,6,0,2,0] [] [] t38361 = true := by
  dsimp only [t38361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70120_ok,t70121_ok,t70122_ok,t70123_ok,t70124_ok]
  decide +kernel
def t38360 : CertTree := (.conflictDup 1 3 7 9)
theorem t38360_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,0,2,7,3] [] [] t38360 = true := by
  decide +kernel
def t38359 : CertTree := (.conflictDup 1 3 6 8)
theorem t38359_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,7,2,0,3] [] [] t38359 = true := by
  decide +kernel
def t38358 : CertTree := (.advance 4 6 t70119)
theorem t38358_ok : checkTreeNode 11 72 8 [6,5,4,0,1,7,0,2,0,3] [] [] t38358 = true := by
  dsimp only [t38358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70119_ok]
  decide +kernel
def t38357 : CertTree := (.conflictDup 0 2 2 4)
theorem t38357_ok : checkTreeNode 11 72 8 [6,5,4,7,1,0,0,2,0,3] [] [] t38357 = true := by
  decide +kernel
def t38356 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38356_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,0,2,0,3] [7] [] t38356 = true := by
  decide +kernel
def t38355 : CertTree := (.conflictDup 6 8 8 10)
theorem t38355_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,7,2,6,3] [] [] t38355 = true := by
  decide +kernel
def t38354 : CertTree := (.conflictDup 4 6 7 9)
theorem t38354_ok : checkTreeNode 11 72 8 [5,0,4,0,1,7,0,2,6,3] [] [] t38354 = true := by
  decide +kernel
def t38353 : CertTree := (.conflictDup 2 4 7 10)
theorem t38353_ok : checkTreeNode 11 72 8 [5,0,4,7,1,0,0,2,6,3] [] [] t38353 = true := by
  decide +kernel
def t38352 : CertTree := (.conflictDup 1 3 7 10)
theorem t38352_ok : checkTreeNode 11 72 8 [5,7,4,0,1,0,0,2,6,3] [] [] t38352 = true := by
  decide +kernel
def t38351 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38351_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,0,2,6,3] [7] [] t38351 = true := by
  decide +kernel
def t38350 : CertTree := (.branch false t70114 [(1,t70115),(3,t70116),(6,t70117),(8,t70118)])
theorem t38350_ok : checkTreeNode 11 72 8 [5,0,4,0,1,6,0,2,0,3] [] [] t38350 = true := by
  dsimp only [t38350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70114_ok,t70115_ok,t70116_ok,t70117_ok,t70118_ok]
  decide +kernel
def t38349 : CertTree := (.conflictDup 1 3 8 10)
theorem t38349_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,0,2,7,3] [] [] t38349 = true := by
  decide +kernel
def t38348 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38348_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,7,2,0,3] [] [] t38348 = true := by
  decide +kernel
def t38347 : CertTree := (.advance 4 6 t70113)
theorem t38347_ok : checkTreeNode 11 72 8 [5,6,4,0,1,7,0,2,0,3] [] [] t38347 = true := by
  dsimp only [t38347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70113_ok]
  decide +kernel
def t38346 : CertTree := (.conflictDup 0 2 2 4)
theorem t38346_ok : checkTreeNode 11 72 8 [5,6,4,7,1,0,0,2,0,3] [] [] t38346 = true := by
  decide +kernel
def t38345 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38345_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,0,2,0,3] [7] [] t38345 = true := by
  decide +kernel
def t18345 : CertTree := (.advance 0 2 t38364)
theorem t18345_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,0,2,6] [] [] t18345 = true := by
  dsimp only [t18345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38364_ok]
  decide +kernel
def t18344 : CertTree := (.dual 10001 [(312,p 0x15294914a40a51c992628f2c518828c2),(313,p 0x15294914a40a51c78e628b2c318818c2),(1875,p 0xa94a48a52078c628b1c318818c2),(938,p 0x54a5242908)] [])
theorem t18344_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,6,2,0] [] [] t18344 = true := by
  decide +kernel
def t18343 : CertTree := (.conflictDup 0 2 4 6)
theorem t18343_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,5,0,2,0] [] [] t18343 = true := by
  decide +kernel
def t18342 : CertTree := (.conflictDup 0 2 3 5)
theorem t18342_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,5,0,2,0] [] [] t18342 = true := by
  decide +kernel
def t18341 : CertTree := (.advance 0 2 t38363)
theorem t18341_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,5,0,2,0] [] [] t18341 = true := by
  dsimp only [t18341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38363_ok]
  decide +kernel
def t18340 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18340_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,0,2,0] [6] [] t18340 = true := by
  decide +kernel
def t18339 : CertTree := (.advance 0 2 t38362)
theorem t18339_ok : checkTreeNode 11 72 7 [3,4,0,0,1,5,0,0,2,0] [] [] t18339 = true := by
  dsimp only [t18339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38362_ok]
  decide +kernel
def t18338 : CertTree := (.dual 2 [(1,p 0x4cf3463142908),(1,p 0x39ce)] [])
theorem t18338_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,0,2,6] [] [] t18338 = true := by
  decide +kernel
def t18337 : CertTree := (.dual 10000 [(1111,p 0x15294914a4133c731468a41852082902),(2222,p 0x54a52479a318a),(2223,p 0xa52839ce)] [])
theorem t18337_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,6,2,0] [] [] t18337 = true := by
  decide +kernel
def t18336 : CertTree := (.advance 0 2 t38361)
theorem t18336_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,6,0,2,0] [] [] t18336 = true := by
  dsimp only [t18336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38361_ok]
  decide +kernel
def t18335 : CertTree := (.conflictDup 0 2 4 6)
theorem t18335_ok : checkTreeNode 11 72 7 [3,4,5,0,1,6,0,0,2,0] [] [] t18335 = true := by
  decide +kernel
def t18334 : CertTree := (.conflictDup 0 2 3 5)
theorem t18334_ok : checkTreeNode 11 72 7 [3,4,5,6,1,0,0,0,2,0] [] [] t18334 = true := by
  decide +kernel
def t18333 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t18333_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,0,2,0] [6] [] t18333 = true := by
  decide +kernel
def t18332 : CertTree := (.conflictDup 1 3 8 10)
theorem t18332_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,0,2,6,3] [] [] t18332 = true := by
  decide +kernel
def t18331 : CertTree := (.dual 10002 [(556,p 0xa94940a49c890628d1483084109),(555,p 0xa94940a49c88e628d1483084109),(556,p 0x54a4a0524e44731458a4187)] [])
theorem t18331_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,6,2,0,3] [] [] t18331 = true := by
  decide +kernel
def t18330 : CertTree := (.dual 9998 [(714,p 0xa94941528e614729118830c410d),(1429,p 0x149485)] [])
theorem t18330_ok : checkTreeNode 11 72 7 [0,5,4,0,1,6,0,2,0,3] [] [] t18330 = true := by
  decide +kernel
def t18329 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18329_ok : checkTreeNode 11 72 7 [0,5,4,6,1,0,0,2,0,3] [] [] t18329 = true := by
  decide +kernel
def t18328 : CertTree := (.branch false t38356 [(3,t38357),(5,t38358),(6,t38359),(8,t38360)])
theorem t18328_ok : checkTreeNode 11 72 7 [6,5,4,0,1,0,0,2,0,3] [] [] t18328 = true := by
  dsimp only [t18328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38356_ok,t38357_ok,t38358_ok,t38359_ok,t38360_ok]
  decide +kernel
def t18327 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18327_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,0,2,0,3] [6] [] t18327 = true := by
  decide +kernel
def t18326 : CertTree := (.branch false t38351 [(1,t38352),(3,t38353),(5,t38354),(6,t38355)])
theorem t18326_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,0,2,6,3] [] [] t18326 = true := by
  dsimp only [t18326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38351_ok,t38352_ok,t38353_ok,t38354_ok,t38355_ok]
  decide +kernel
def t18325 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18325_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,6,2,0,3] [] [] t18325 = true := by
  decide +kernel
def t18324 : CertTree := (.advance 4 6 t38350)
theorem t18324_ok : checkTreeNode 11 72 7 [5,0,4,0,1,6,0,2,0,3] [] [] t18324 = true := by
  dsimp only [t18324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38350_ok]
  decide +kernel
def t18323 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18323_ok : checkTreeNode 11 72 7 [5,0,4,6,1,0,0,2,0,3] [] [] t18323 = true := by
  decide +kernel
def t18322 : CertTree := (.branch false t38345 [(3,t38346),(5,t38347),(6,t38348),(8,t38349)])
theorem t18322_ok : checkTreeNode 11 72 7 [5,6,4,0,1,0,0,2,0,3] [] [] t18322 = true := by
  dsimp only [t18322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38345_ok,t38346_ok,t38347_ok,t38348_ok,t38349_ok]
  decide +kernel
def t18321 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18321_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,0,2,0,3] [6] [] t18321 = true := by
  decide +kernel
def t6650 : CertTree := (.conflictDup 0 2 8 10)
theorem t6650_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,0,2,5] [] [] t6650 = true := by
  decide +kernel
def t6649 : CertTree := (.conflictDup 0 2 7 9)
theorem t6649_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,5,2,0] [] [] t6649 = true := by
  decide +kernel
def t6648 : CertTree := (.branch false t18340 [(2,t18341),(3,t18342),(5,t18343),(7,t18344),(9,t18345)])
theorem t6648_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,5,0,2,0] [] [] t6648 = true := by
  dsimp only [t6648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18340_ok,t18341_ok,t18342_ok,t18343_ok,t18344_ok,t18345_ok]
  decide +kernel
def t6647 : CertTree := (.advance 4 6 t18339)
theorem t6647_ok : checkTreeNode 11 72 6 [3,4,0,0,1,5,0,0,2,0] [] [] t6647 = true := by
  dsimp only [t6647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18339_ok]
  decide +kernel
def t6646 : CertTree := (.dual 10000 [(1111,p 0x2a52925553c731439882c518828c2),(1389,p 0x1529492679a318a),(278,p 0x54a52499e318c),(278,p 0x1529491e318c),(277,p 0x54a52439ce),(1111,p 0x5294)] [])
theorem t6646_ok : checkTreeNode 11 72 6 [3,4,0,5,1,0,0,0,2,0] [] [] t6646 = true := by
  decide +kernel
def t6645 : CertTree := (.branch false t18333 [(3,t18334),(5,t18335),(6,t18336),(7,t18337),(9,t18338)])
theorem t6645_ok : checkTreeNode 11 72 6 [3,4,5,0,1,0,0,0,2,0] [] [] t6645 = true := by
  dsimp only [t6645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18333_ok,t18334_ok,t18335_ok,t18336_ok,t18337_ok,t18338_ok]
  decide +kernel
def t6644 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t6644_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,0,2,0] [5] [] t6644 = true := by
  decide +kernel
def t6643 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t6643_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,2,5,3] [] [] t6643 = true := by
  decide +kernel
def t6642 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6642_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,5,2,0,3] [] [] t6642 = true := by
  decide +kernel
def t6641 : CertTree := (.dual 16 [(2,p 0x1529282a41cc20e51a31062c7),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t6641_ok : checkTreeNode 11 72 6 [0,0,4,0,1,5,0,2,0,3] [] [] t6641 = true := by
  decide +kernel
def t6640 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6640_ok : checkTreeNode 11 72 6 [0,0,4,5,1,0,0,2,0,3] [] [] t6640 = true := by
  decide +kernel
def t6639 : CertTree := (.branch false t18327 [(0,t18328),(3,t18329),(5,t18330),(6,t18331),(8,t18332)])
theorem t6639_ok : checkTreeNode 11 72 6 [0,5,4,0,1,0,0,2,0,3] [] [] t6639 = true := by
  dsimp only [t6639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18327_ok,t18328_ok,t18329_ok,t18330_ok,t18331_ok,t18332_ok]
  decide +kernel
def t6638 : CertTree := (.branch false t18321 [(1,t18322),(3,t18323),(5,t18324),(6,t18325),(8,t18326)])
theorem t6638_ok : checkTreeNode 11 72 6 [5,0,4,0,1,0,0,2,0,3] [] [] t6638 = true := by
  dsimp only [t6638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18321_ok,t18322_ok,t18323_ok,t18324_ok,t18325_ok,t18326_ok]
  decide +kernel
def t6637 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6637_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,2,0,3] [5] [] t6637 = true := by
  decide +kernel
def t1886 : CertTree := (.branch false t6644 [(2,t6645),(3,t6646),(5,t6647),(6,t6648),(7,t6649),(9,t6650)])
theorem t1886_ok : checkTreeNode 11 72 5 [3,4,0,0,1,0,0,0,2,0] [] [] t1886 = true := by
  dsimp only [t1886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6644_ok,t6645_ok,t6646_ok,t6647_ok,t6648_ok,t6649_ok,t6650_ok]
  decide +kernel
def t1885 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e6962882),(2,p 0xa94a4955511cc51a5922082),(2,p 0xa94a4953cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t1885_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,0,2,0] [4] [] t1885 = true := by
  decide +kernel
def t1884 : CertTree := (.dual 9999 [(294,p 0xaaa518a34d2c7),(882,p 0x99a318a2cb1c5),(1765,p 0x89a318a2c71c5),(294,p 0x79a318a2c7143),(294,p 0xd18c5063183)] [])
theorem t1884_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,2,4,3] [] [] t1884 = true := by
  decide +kernel
def t1883 : CertTree := (.dual 10002 [(556,p 0x2a5250292722418a3cb2c7),(740,p 0x2a5250292722418a2cb2c7),(185,p 0x2a5250292722418a2cb1c7),(186,p 0xa94940a49c2908145)] [])
theorem t1883_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,4,2,0,3] [] [] t1883 = true := by
  decide +kernel
def t1882 : CertTree := (.dual 10000 [(714,p 0x2a525054a39851ca44d34b),(238,p 0x2a5250347145),(477,p 0xa949407145),(1428,p 0x7143),(3572,p 0x3)] [])
theorem t1882_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,0,2,0,3] [] [] t1882 = true := by
  decide +kernel
def t1881 : CertTree := (.dual 10001 [(761,p 0x2a525055320c510620d2cb),(272,p 0x2a525054d18c50c620b245),(163,p 0x2a525044d18c50c620b245),(108,p 0x2a525044d18c50c6209145),(1957,p 0x4a52143),(3152,p 0x3)] [])
theorem t1881_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,0,2,0,3] [] [] t1881 = true := by
  decide +kernel
def t1880 : CertTree := (.branch false t6637 [(0,t6638),(1,t6639),(3,t6640),(5,t6641),(6,t6642),(8,t6643)])
theorem t1880_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,0,2,0,3] [] [] t1880 = true := by
  dsimp only [t1880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6637_ok,t6638_ok,t6639_ok,t6640_ok,t6641_ok,t6642_ok,t6643_ok]
  decide +kernel
end Pure11L72
