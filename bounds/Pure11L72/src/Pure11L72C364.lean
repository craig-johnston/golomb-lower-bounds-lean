import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207287 : CertTree := (.conflictDup 3 6 6 8)
theorem t207287_ok : checkTreeNode 11 72 13 [5,3,0,9,1,6,12,4,11,2] [] [] t207287 = true := by
  decide +kernel
def t207286 : CertTree := (.conflictDup 1 3 7 9)
theorem t207286_ok : checkTreeNode 11 72 13 [5,3,12,9,1,6,0,4,11,2] [] [] t207286 = true := by
  decide +kernel
def t207285 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t207285_ok : checkTreeNode 11 72 13 [5,3,0,9,1,6,0,4,11,2] [12] [] t207285 = true := by
  decide +kernel
def t207284 : CertTree := (.conflictDup 4 6 7 9)
theorem t207284_ok : checkTreeNode 11 72 13 [5,3,0,6,1,12,10,4,9,2] [] [] t207284 = true := by
  decide +kernel
def t207283 : CertTree := (.conflictDup 1 3 7 10)
theorem t207283_ok : checkTreeNode 11 72 13 [5,3,12,6,1,0,10,4,9,2] [] [] t207283 = true := by
  decide +kernel
def t207282 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207282_ok : checkTreeNode 11 72 13 [5,3,0,6,1,0,10,4,9,2] [12] [] t207282 = true := by
  decide +kernel
def t207281 : CertTree := (.conflictDup 3 6 6 8)
theorem t207281_ok : checkTreeNode 11 72 13 [5,3,0,6,1,9,12,4,11,2] [] [] t207281 = true := by
  decide +kernel
def t207280 : CertTree := (.conflictDup 1 3 7 9)
theorem t207280_ok : checkTreeNode 11 72 13 [5,3,12,6,1,9,0,4,11,2] [] [] t207280 = true := by
  decide +kernel
def t207279 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t207279_ok : checkTreeNode 11 72 13 [5,3,0,6,1,9,0,4,11,2] [12] [] t207279 = true := by
  decide +kernel
def t182806 : CertTree := (.branch false t207285 [(2,t207286),(6,t207287)])
theorem t182806_ok : checkTreeNode 11 72 12 [5,3,0,9,1,6,0,4,11,2] [] [] t182806 = true := by
  dsimp only [t182806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207285_ok,t207286_ok,t207287_ok]
  decide +kernel
def t182805 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182805_ok : checkTreeNode 11 72 12 [5,3,0,9,1,6,11,4,0,2] [] [] t182805 = true := by
  decide +kernel
def t182804 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t182804_ok : checkTreeNode 11 72 12 [5,3,11,9,1,6,0,4,0,2] [] [] t182804 = true := by
  decide +kernel
def t182803 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182803_ok : checkTreeNode 11 72 12 [5,3,0,9,1,6,0,4,0,2] [11] [] t182803 = true := by
  decide +kernel
def t182802 : CertTree := (.branch false t207282 [(2,t207283),(5,t207284)])
theorem t182802_ok : checkTreeNode 11 72 12 [5,3,0,6,1,0,10,4,9,2] [] [] t182802 = true := by
  dsimp only [t182802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207282_ok,t207283_ok,t207284_ok]
  decide +kernel
def t182801 : CertTree := (.conflictDup 4 6 8 10)
theorem t182801_ok : checkTreeNode 11 72 12 [5,3,0,6,1,11,9,4,10,2] [] [] t182801 = true := by
  decide +kernel
def t182800 : CertTree := (.conflictDup 1 3 7 9)
theorem t182800_ok : checkTreeNode 11 72 12 [5,3,11,6,1,0,9,4,10,2] [] [] t182800 = true := by
  decide +kernel
def t182799 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182799_ok : checkTreeNode 11 72 12 [5,3,0,6,1,0,9,4,10,2] [11] [] t182799 = true := by
  decide +kernel
def t182798 : CertTree := (.branch false t207279 [(2,t207280),(6,t207281)])
theorem t182798_ok : checkTreeNode 11 72 12 [5,3,0,6,1,9,0,4,11,2] [] [] t182798 = true := by
  dsimp only [t182798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207279_ok,t207280_ok,t207281_ok]
  decide +kernel
def t182797 : CertTree := (.dual 11 [(1,p 0x15292814938a4984a4a34618828c2)] [])
theorem t182797_ok : checkTreeNode 11 72 12 [5,3,0,6,1,9,11,4,0,2] [] [] t182797 = true := by
  decide +kernel
def t182796 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182796_ok : checkTreeNode 11 72 12 [5,3,11,6,1,9,0,4,0,2] [] [] t182796 = true := by
  decide +kernel
def t182795 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182795_ok : checkTreeNode 11 72 12 [5,3,0,6,1,9,0,4,0,2] [11] [] t182795 = true := by
  decide +kernel
def t149832 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t149832_ok : checkTreeNode 11 72 11 [5,3,0,0,1,6,10,4,9,2] [] [] t149832 = true := by
  decide +kernel
def t149831 : CertTree := (.conflictDup 3 5 8 10)
theorem t149831_ok : checkTreeNode 11 72 11 [5,3,0,10,1,6,0,4,9,2] [] [] t149831 = true := by
  decide +kernel
def t149830 : CertTree := (.conflictDup 1 3 7 9)
theorem t149830_ok : checkTreeNode 11 72 11 [5,3,10,0,1,6,0,4,9,2] [] [] t149830 = true := by
  decide +kernel
def t149829 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149829_ok : checkTreeNode 11 72 11 [5,3,0,0,1,6,0,4,9,2] [10] [] t149829 = true := by
  decide +kernel
def t149828 : CertTree := (.branch false t182803 [(2,t182804),(6,t182805),(8,t182806)])
theorem t149828_ok : checkTreeNode 11 72 11 [5,3,0,9,1,6,0,4,0,2] [] [] t149828 = true := by
  dsimp only [t149828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182803_ok,t182804_ok,t182805_ok,t182806_ok]
  decide +kernel
def t149827 : CertTree := (.conflictDup 1 3 8 10)
theorem t149827_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,0,4,10,2] [] [] t149827 = true := by
  decide +kernel
def t149826 : CertTree := (.conflictDup 0 3 4 7)
theorem t149826_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,10,4,0,2] [] [] t149826 = true := by
  decide +kernel
def t149825 : CertTree := (.conflictDup 0 3 3 6)
theorem t149825_ok : checkTreeNode 11 72 11 [5,3,9,10,1,6,0,4,0,2] [] [] t149825 = true := by
  decide +kernel
def t149824 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149824_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,0,4,0,2] [10] [] t149824 = true := by
  decide +kernel
def t149823 : CertTree := (.advance 8 10 t182802)
theorem t149823_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,10,4,9,2] [] [] t149823 = true := by
  dsimp only [t149823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182802_ok]
  decide +kernel
def t149822 : CertTree := (.conflictDup 4 6 8 10)
theorem t149822_ok : checkTreeNode 11 72 11 [5,3,0,6,1,10,0,4,9,2] [] [] t149822 = true := by
  decide +kernel
def t149821 : CertTree := (.conflictDup 1 3 7 9)
theorem t149821_ok : checkTreeNode 11 72 11 [5,3,10,6,1,0,0,4,9,2] [] [] t149821 = true := by
  decide +kernel
def t149820 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149820_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,0,4,9,2] [10] [] t149820 = true := by
  decide +kernel
def t149819 : CertTree := (.branch false t182799 [(2,t182800),(5,t182801)])
theorem t149819_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,9,4,10,2] [] [] t149819 = true := by
  dsimp only [t149819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182799_ok,t182800_ok,t182801_ok]
  decide +kernel
def t149818 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t149818_ok : checkTreeNode 11 72 11 [5,3,0,6,1,10,9,4,0,2] [] [] t149818 = true := by
  decide +kernel
def t149817 : CertTree := (.conflictDup 1 3 6 8)
theorem t149817_ok : checkTreeNode 11 72 11 [5,3,10,6,1,0,9,4,0,2] [] [] t149817 = true := by
  decide +kernel
def t149816 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149816_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,9,4,0,2] [10] [] t149816 = true := by
  decide +kernel
def t149815 : CertTree := (.branch false t182795 [(2,t182796),(6,t182797),(8,t182798)])
theorem t149815_ok : checkTreeNode 11 72 11 [5,3,0,6,1,9,0,4,0,2] [] [] t149815 = true := by
  dsimp only [t149815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182795_ok,t182796_ok,t182797_ok,t182798_ok]
  decide +kernel
def t149814 : CertTree := (.conflictDup 0 3 7 9)
theorem t149814_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,7,4,10,2] [] [] t149814 = true := by
  decide +kernel
def t149813 : CertTree := (.conflictDup 4 6 6 8)
theorem t149813_ok : checkTreeNode 11 72 11 [5,3,6,0,1,10,7,4,0,2] [] [] t149813 = true := by
  decide +kernel
def t149812 : CertTree := (.conflictDup 3 5 6 8)
theorem t149812_ok : checkTreeNode 11 72 11 [5,3,6,10,1,0,7,4,0,2] [] [] t149812 = true := by
  decide +kernel
def t149811 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149811_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,7,4,0,2] [10] [] t149811 = true := by
  decide +kernel
def t110589 : CertTree := (.conflictDup 1 3 8 10)
theorem t110589_ok : checkTreeNode 11 72 10 [7,3,8,0,1,5,0,4,9,2] [] [] t110589 = true := by
  decide +kernel
def t110588 : CertTree := (.conflictDup 0 3 5 8)
theorem t110588_ok : checkTreeNode 11 72 10 [7,3,8,0,1,5,9,4,0,2] [] [] t110588 = true := by
  decide +kernel
def t110587 : CertTree := (.conflictDup 0 2 3 5)
theorem t110587_ok : checkTreeNode 11 72 10 [7,3,8,9,1,5,0,4,0,2] [] [] t110587 = true := by
  decide +kernel
def t110586 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110586_ok : checkTreeNode 11 72 10 [7,3,8,0,1,5,0,4,0,2] [9] [] t110586 = true := by
  decide +kernel
def t110585 : CertTree := (.branch false t149829 [(2,t149830),(3,t149831),(6,t149832)])
theorem t110585_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,0,4,9,2] [] [] t110585 = true := by
  dsimp only [t110585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149829_ok,t149830_ok,t149831_ok,t149832_ok]
  decide +kernel
def t110584 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t110584_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,9,4,0,2] [] [] t110584 = true := by
  decide +kernel
def t110583 : CertTree := (.advance 3 5 t149828)
theorem t110583_ok : checkTreeNode 11 72 10 [5,3,0,9,1,6,0,4,0,2] [] [] t110583 = true := by
  dsimp only [t110583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149828_ok]
  decide +kernel
def t110582 : CertTree := (.branch false t149824 [(3,t149825),(6,t149826),(8,t149827)])
theorem t110582_ok : checkTreeNode 11 72 10 [5,3,9,0,1,6,0,4,0,2] [] [] t110582 = true := by
  dsimp only [t110582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149824_ok,t149825_ok,t149826_ok,t149827_ok]
  decide +kernel
def t110581 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t110581_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,0,4,0,2] [9] [] t110581 = true := by
  decide +kernel
def t110580 : CertTree := (.branch false t149820 [(2,t149821),(5,t149822),(6,t149823)])
theorem t110580_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,0,4,9,2] [] [] t110580 = true := by
  dsimp only [t110580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149820_ok,t149821_ok,t149822_ok,t149823_ok]
  decide +kernel
def t110579 : CertTree := (.branch false t149816 [(2,t149817),(5,t149818),(8,t149819)])
theorem t110579_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,9,4,0,2] [] [] t110579 = true := by
  dsimp only [t110579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149816_ok,t149817_ok,t149818_ok,t149819_ok]
  decide +kernel
def t110578 : CertTree := (.advance 4 6 t149815)
theorem t110578_ok : checkTreeNode 11 72 10 [5,3,0,6,1,9,0,4,0,2] [] [] t110578 = true := by
  dsimp only [t110578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149815_ok]
  decide +kernel
def t110577 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t110577_ok : checkTreeNode 11 72 10 [5,3,9,6,1,0,0,4,0,2] [] [] t110577 = true := by
  decide +kernel
def t110576 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t110576_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,0,4,0,2] [9] [] t110576 = true := by
  decide +kernel
def t110575 : CertTree := (.branch false t149811 [(3,t149812),(5,t149813),(8,t149814)])
theorem t110575_ok : checkTreeNode 11 72 10 [5,3,6,0,1,0,7,4,0,2] [] [] t110575 = true := by
  dsimp only [t110575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149811_ok,t149812_ok,t149813_ok,t149814_ok]
  decide +kernel
def t70866 : CertTree := (.conflictDup 0 2 8 10)
theorem t70866_ok : checkTreeNode 11 72 9 [7,3,0,0,1,5,0,4,8,2] [] [] t70866 = true := by
  decide +kernel
def t70865 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70865_ok : checkTreeNode 11 72 9 [7,3,0,0,1,5,8,4,0,2] [] [] t70865 = true := by
  decide +kernel
def t70864 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t70864_ok : checkTreeNode 11 72 9 [7,3,0,8,1,5,0,4,0,2] [] [] t70864 = true := by
  decide +kernel
def t70863 : CertTree := (.branch false t110586 [(3,t110587),(6,t110588),(8,t110589)])
theorem t70863_ok : checkTreeNode 11 72 9 [7,3,8,0,1,5,0,4,0,2] [] [] t70863 = true := by
  dsimp only [t70863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110586_ok,t110587_ok,t110588_ok,t110589_ok]
  decide +kernel
def t70862 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70862_ok : checkTreeNode 11 72 9 [7,3,0,0,1,5,0,4,0,2] [8] [] t70862 = true := by
  decide +kernel
def t70861 : CertTree := (.conflictDup 0 2 8 10)
theorem t70861_ok : checkTreeNode 11 72 9 [7,3,0,5,1,0,0,4,8,2] [] [] t70861 = true := by
  decide +kernel
def t70860 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70860_ok : checkTreeNode 11 72 9 [7,3,0,5,1,0,8,4,0,2] [] [] t70860 = true := by
  decide +kernel
def t70859 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t70859_ok : checkTreeNode 11 72 9 [7,3,0,5,1,8,0,4,0,2] [] [] t70859 = true := by
  decide +kernel
def t70858 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70858_ok : checkTreeNode 11 72 9 [7,3,8,5,1,0,0,4,0,2] [] [] t70858 = true := by
  decide +kernel
def t70857 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70857_ok : checkTreeNode 11 72 9 [7,3,0,5,1,0,0,4,0,2] [8] [] t70857 = true := by
  decide +kernel
def t70856 : CertTree := (.branch false t110581 [(2,t110582),(3,t110583),(6,t110584),(8,t110585)])
theorem t70856_ok : checkTreeNode 11 72 9 [5,3,0,0,1,6,0,4,0,2] [] [] t70856 = true := by
  dsimp only [t70856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110581_ok,t110582_ok,t110583_ok,t110584_ok,t110585_ok]
  decide +kernel
def t70855 : CertTree := (.branch false t110576 [(2,t110577),(5,t110578),(6,t110579),(8,t110580)])
theorem t70855_ok : checkTreeNode 11 72 9 [5,3,0,6,1,0,0,4,0,2] [] [] t70855 = true := by
  dsimp only [t70855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110576_ok,t110577_ok,t110578_ok,t110579_ok,t110580_ok]
  decide +kernel
def t70854 : CertTree := (.advance 1 3 t110575)
theorem t70854_ok : checkTreeNode 11 72 9 [5,3,6,0,1,0,7,4,0,2] [] [] t70854 = true := by
  dsimp only [t70854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110575_ok]
  decide +kernel
def t38907 : CertTree := (.dual 10004 [(725,p 0x2a51cc28e51e68c310b),(434,p 0x1ce71a3863105),(145,p 0x739c3863105),(435,p 0x3863105)] [])
theorem t38907_ok : checkTreeNode 11 72 8 [0,3,0,0,1,5,0,4,7,2] [] [] t38907 = true := by
  decide +kernel
def t38906 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t38906_ok : checkTreeNode 11 72 8 [0,3,0,0,1,5,7,4,0,2] [] [] t38906 = true := by
  decide +kernel
def t38905 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t38905_ok : checkTreeNode 11 72 8 [0,3,0,7,1,5,0,4,0,2] [] [] t38905 = true := by
  decide +kernel
def t38904 : CertTree := (.dual 13 [(1,p 0xa94941528e614728f18830c410d),(1,p 0xa929405)] [])
theorem t38904_ok : checkTreeNode 11 72 8 [0,3,7,0,1,5,0,4,0,2] [] [] t38904 = true := by
  decide +kernel
def t38903 : CertTree := (.branch false t70862 [(2,t70863),(3,t70864),(6,t70865),(8,t70866)])
theorem t38903_ok : checkTreeNode 11 72 8 [7,3,0,0,1,5,0,4,0,2] [] [] t38903 = true := by
  dsimp only [t38903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70862_ok,t70863_ok,t70864_ok,t70865_ok,t70866_ok]
  decide +kernel
def t38902 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t38902_ok : checkTreeNode 11 72 8 [0,3,0,0,1,5,0,4,0,2] [7] [] t38902 = true := by
  decide +kernel
def t38901 : CertTree := (.dual 20 [(1,p 0x2a78e628631058a3107),(1,p 0x2268c628631058a3107),(6,p 0x44d18c5063185)] [])
theorem t38901_ok : checkTreeNode 11 72 8 [0,3,0,5,1,0,0,4,7,2] [] [] t38901 = true := by
  decide +kernel
def t38900 : CertTree := (.dual 9 [(1,p 0xa94940a49c890628731058a310b),(1,p 0x29290c6305),(1,p 0x129483)] [])
theorem t38900_ok : checkTreeNode 11 72 8 [0,3,0,5,1,0,7,4,0,2] [] [] t38900 = true := by
  decide +kernel
def t38899 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t38899_ok : checkTreeNode 11 72 8 [0,3,0,5,1,7,0,4,0,2] [] [] t38899 = true := by
  decide +kernel
def t38898 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t38898_ok : checkTreeNode 11 72 8 [0,3,7,5,1,0,0,4,0,2] [] [] t38898 = true := by
  decide +kernel
def t38897 : CertTree := (.branch false t70857 [(2,t70858),(5,t70859),(6,t70860),(8,t70861)])
theorem t38897_ok : checkTreeNode 11 72 8 [7,3,0,5,1,0,0,4,0,2] [] [] t38897 = true := by
  dsimp only [t38897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70857_ok,t70858_ok,t70859_ok,t70860_ok,t70861_ok]
  decide +kernel
def t38896 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t38896_ok : checkTreeNode 11 72 8 [0,3,0,5,1,0,0,4,0,2] [7] [] t38896 = true := by
  decide +kernel
def t38895 : CertTree := (.conflictDup 0 2 8 10)
theorem t38895_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,0,4,7,2] [] [] t38895 = true := by
  decide +kernel
def t38894 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38894_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,7,4,0,2] [] [] t38894 = true := by
  decide +kernel
def t38893 : CertTree := (.conflictDup 1 3 4 6)
theorem t38893_ok : checkTreeNode 11 72 8 [6,3,5,0,1,7,0,4,0,2] [] [] t38893 = true := by
  decide +kernel
def t38892 : CertTree := (.conflictDup 1 3 3 5)
theorem t38892_ok : checkTreeNode 11 72 8 [6,3,5,7,1,0,0,4,0,2] [] [] t38892 = true := by
  decide +kernel
def t38891 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38891_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,0,4,0,2] [7] [] t38891 = true := by
  decide +kernel
def t38890 : CertTree := (.dual 4 [(2,p 0x34631458e18c4)] [])
theorem t38890_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,6,4,7,2] [] [] t38890 = true := by
  decide +kernel
def t38889 : CertTree := (.conflictDup 0 2 4 6)
theorem t38889_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,6,4,0,2] [] [] t38889 = true := by
  decide +kernel
def t38888 : CertTree := (.conflictDup 0 2 3 5)
theorem t38888_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,6,4,0,2] [] [] t38888 = true := by
  decide +kernel
def t38887 : CertTree := (.conflictDup 1 3 6 8)
theorem t38887_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,6,4,0,2] [] [] t38887 = true := by
  decide +kernel
def t38886 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38886_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,6,4,0,2] [7] [] t38886 = true := by
  decide +kernel
def t38885 : CertTree := (.advance 0 2 t70856)
theorem t38885_ok : checkTreeNode 11 72 8 [5,3,0,0,1,6,0,4,0,2] [] [] t38885 = true := by
  dsimp only [t38885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70856_ok]
  decide +kernel
def t38884 : CertTree := (.advance 0 2 t70855)
theorem t38884_ok : checkTreeNode 11 72 8 [5,3,0,6,1,0,0,4,0,2] [] [] t38884 = true := by
  dsimp only [t38884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70855_ok]
  decide +kernel
def t38883 : CertTree := (.conflictDup 1 3 8 10)
theorem t38883_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,0,4,7,2] [] [] t38883 = true := by
  decide +kernel
def t38882 : CertTree := (.advance 0 2 t70854)
theorem t38882_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,7,4,0,2] [] [] t38882 = true := by
  dsimp only [t38882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70854_ok]
  decide +kernel
def t38881 : CertTree := (.conflictDup 0 2 4 6)
theorem t38881_ok : checkTreeNode 11 72 8 [5,3,6,0,1,7,0,4,0,2] [] [] t38881 = true := by
  decide +kernel
def t38880 : CertTree := (.conflictDup 0 2 3 5)
theorem t38880_ok : checkTreeNode 11 72 8 [5,3,6,7,1,0,0,4,0,2] [] [] t38880 = true := by
  decide +kernel
def t38879 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38879_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,0,4,0,2] [7] [] t38879 = true := by
  decide +kernel
def t18718 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t18718_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,5,4,6,2] [] [] t18718 = true := by
  decide +kernel
def t18717 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t18717_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,5,4,0,2] [] [] t18717 = true := by
  decide +kernel
def t18716 : CertTree := (.dual 10000 [(217,p 0xa94940a49ca90628731068a310b),(870,p 0xa94940a49c890628731058a310b),(652,p 0x29290c6305),(870,p 0x149485)] [])
theorem t18716_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,5,4,0,2] [] [] t18716 = true := by
  decide +kernel
def t18715 : CertTree := (.conflictDup 1 3 6 8)
theorem t18715_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,5,4,0,2] [] [] t18715 = true := by
  decide +kernel
def t18714 : CertTree := (.conflictDup 0 2 6 8)
theorem t18714_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,5,4,0,2] [] [] t18714 = true := by
  decide +kernel
def t18713 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18713_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,5,4,0,2] [6] [] t18713 = true := by
  decide +kernel
def t18712 : CertTree := (.branch false t38902 [(0,t38903),(2,t38904),(3,t38905),(6,t38906),(8,t38907)])
theorem t18712_ok : checkTreeNode 11 72 7 [0,3,0,0,1,5,0,4,0,2] [] [] t18712 = true := by
  dsimp only [t18712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38902_ok,t38903_ok,t38904_ok,t38905_ok,t38906_ok,t38907_ok]
  decide +kernel
def t18711 : CertTree := (.branch false t38896 [(0,t38897),(2,t38898),(5,t38899),(6,t38900),(8,t38901)])
theorem t18711_ok : checkTreeNode 11 72 7 [0,3,0,5,1,0,0,4,0,2] [] [] t18711 = true := by
  dsimp only [t18711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38896_ok,t38897_ok,t38898_ok,t38899_ok,t38900_ok,t38901_ok]
  decide +kernel
def t18710 : CertTree := (.conflictDup 1 3 8 10)
theorem t18710_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,0,4,6,2] [] [] t18710 = true := by
  decide +kernel
def t18709 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18709_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,6,4,0,2] [] [] t18709 = true := by
  decide +kernel
def t18708 : CertTree := (.dual 10002 [(682,p 0xa94941528e614728d18830c410b),(227,p 0xa94941520e610728d18830c410b),(455,p 0xa949405),(4545,p 0x3)] [])
theorem t18708_ok : checkTreeNode 11 72 7 [0,3,5,0,1,6,0,4,0,2] [] [] t18708 = true := by
  decide +kernel
def t18707 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18707_ok : checkTreeNode 11 72 7 [0,3,5,6,1,0,0,4,0,2] [] [] t18707 = true := by
  decide +kernel
def t18706 : CertTree := (.branch false t38891 [(3,t38892),(5,t38893),(6,t38894),(8,t38895)])
theorem t18706_ok : checkTreeNode 11 72 7 [6,3,5,0,1,0,0,4,0,2] [] [] t18706 = true := by
  dsimp only [t18706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38891_ok,t38892_ok,t38893_ok,t38894_ok,t38895_ok]
  decide +kernel
def t18705 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18705_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,0,4,0,2] [6] [] t18705 = true := by
  decide +kernel
def t18704 : CertTree := (.conflictDup 0 2 8 10)
theorem t18704_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,4,6,2] [] [] t18704 = true := by
  decide +kernel
def t18703 : CertTree := (.branch false t38886 [(2,t38887),(3,t38888),(5,t38889),(8,t38890)])
theorem t18703_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,6,4,0,2] [] [] t18703 = true := by
  dsimp only [t18703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38886_ok,t38887_ok,t38888_ok,t38889_ok,t38890_ok]
  decide +kernel
def t18702 : CertTree := (.advance 4 6 t38885)
theorem t18702_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,0,4,0,2] [] [] t18702 = true := by
  dsimp only [t18702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38885_ok]
  decide +kernel
def t18701 : CertTree := (.advance 3 5 t38884)
theorem t18701_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,0,4,0,2] [] [] t18701 = true := by
  dsimp only [t18701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38884_ok]
  decide +kernel
def t18700 : CertTree := (.branch false t38879 [(3,t38880),(5,t38881),(6,t38882),(8,t38883)])
theorem t18700_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,0,4,0,2] [] [] t18700 = true := by
  dsimp only [t18700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38879_ok,t38880_ok,t38881_ok,t38882_ok,t38883_ok]
  decide +kernel
def t18699 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18699_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,4,0,2] [6] [] t18699 = true := by
  decide +kernel
def t6807 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6807_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,4,5,2] [] [] t6807 = true := by
  decide +kernel
def t6806 : CertTree := (.branch false t18713 [(0,t18714),(2,t18715),(3,t18716),(5,t18717),(8,t18718)])
theorem t6806_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,5,4,0,2] [] [] t6806 = true := by
  dsimp only [t6806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18713_ok,t18714_ok,t18715_ok,t18716_ok,t18717_ok,t18718_ok]
  decide +kernel
def t6805 : CertTree := (.advance 4 6 t18712)
theorem t6805_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,0,4,0,2] [] [] t6805 = true := by
  dsimp only [t6805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18712_ok]
  decide +kernel
def t6804 : CertTree := (.advance 3 5 t18711)
theorem t6804_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,0,4,0,2] [] [] t6804 = true := by
  dsimp only [t6804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18711_ok]
  decide +kernel
def t6803 : CertTree := (.branch false t18705 [(0,t18706),(3,t18707),(5,t18708),(6,t18709),(8,t18710)])
theorem t6803_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,0,4,0,2] [] [] t6803 = true := by
  dsimp only [t6803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18705_ok,t18706_ok,t18707_ok,t18708_ok,t18709_ok,t18710_ok]
  decide +kernel
def t6802 : CertTree := (.branch false t18699 [(2,t18700),(3,t18701),(5,t18702),(6,t18703),(8,t18704)])
theorem t6802_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,0,4,0,2] [] [] t6802 = true := by
  dsimp only [t6802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18699_ok,t18700_ok,t18701_ok,t18702_ok,t18703_ok,t18704_ok]
  decide +kernel
def t6801 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6801_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,4,0,2] [5] [] t6801 = true := by
  decide +kernel
def t1939 : CertTree := (.branch false t6801 [(0,t6802),(2,t6803),(3,t6804),(5,t6805),(6,t6806),(8,t6807)])
theorem t1939_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,4,0,2] [] [] t1939 = true := by
  dsimp only [t1939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6801_ok,t6802_ok,t6803_ok,t6804_ok,t6805_ok,t6806_ok,t6807_ok]
  decide +kernel
end Pure11L72
