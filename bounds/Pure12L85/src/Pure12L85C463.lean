import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208188 : CertTree := (.conflictDup 1 3 8 10)
theorem t208188_ok : checkTreeNode 12 85 16 [1,2,15,9,5,8,12,6,10,7,4] [] [] t208188 = true := by
  decide +kernel
def t208187 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208187_ok : checkTreeNode 12 85 16 [1,2,0,9,5,8,12,6,10,7,4] [15] [] t208187 = true := by
  decide +kernel
def t201768 : CertTree := (.branch false t208187 [(2,t208188)])
theorem t201768_ok : checkTreeNode 12 85 15 [1,2,0,9,5,8,12,6,10,7,4] [] [] t201768 = true := by
  dsimp only [t201768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208187_ok,t208188_ok]
  decide +kernel
def t186977 : CertTree := (.advance 3 5 t201768)
theorem t186977_ok : checkTreeNode 12 85 14 [1,2,0,9,5,8,12,6,10,7,4] [] [] t186977 = true := by
  dsimp only [t186977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201768_ok]
  decide +kernel
def t158807 : CertTree := (.advance 4 6 t186977)
theorem t158807_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,12,6,10,7,4] [] [] t158807 = true := by
  dsimp only [t158807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186977_ok]
  decide +kernel
def t158806 : CertTree := (.conflictDup 2 4 8 11)
theorem t158806_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,0,6,10,7,4] [] [] t158806 = true := by
  decide +kernel
def t158805 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158805_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,0,6,10,7,4] [12] [] t158805 = true := by
  decide +kernel
def t158804 : CertTree := (.conflictDup 4 7 8 11)
theorem t158804_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,10,6,12,7,4] [] [] t158804 = true := by
  decide +kernel
def t158803 : CertTree := (.conflictDup 0 4 5 8)
theorem t158803_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,10,6,0,7,4] [] [] t158803 = true := by
  decide +kernel
def t158802 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158802_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,10,6,0,7,4] [12] [] t158802 = true := by
  decide +kernel
def t158801 : CertTree := (.conflictDup 5 7 8 11)
theorem t158801_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,9,6,10,7,4] [] [] t158801 = true := by
  decide +kernel
def t158800 : CertTree := (.conflictDup 1 5 7 11)
theorem t158800_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,9,6,10,7,4] [] [] t158800 = true := by
  decide +kernel
def t158799 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158799_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,9,6,10,7,4] [12] [] t158799 = true := by
  decide +kernel
def t158798 : CertTree := (.conflictDup 5 7 8 11)
theorem t158798_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,12,6,10,7,4] [] [] t158798 = true := by
  decide +kernel
def t158797 : CertTree := (.conflictDup 1 5 7 11)
theorem t158797_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,0,6,10,7,4] [] [] t158797 = true := by
  decide +kernel
def t158796 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158796_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,0,6,10,7,4] [12] [] t158796 = true := by
  decide +kernel
def t158795 : CertTree := (.conflictDup 5 7 8 10)
theorem t158795_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,10,6,12,7,4] [] [] t158795 = true := by
  decide +kernel
def t158794 : CertTree := (.conflictDup 2 5 5 8)
theorem t158794_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,10,6,0,7,4] [] [] t158794 = true := by
  decide +kernel
def t158793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158793_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,10,6,0,7,4] [12] [] t158793 = true := by
  decide +kernel
def t119589 : CertTree := (.branch false t158805 [(2,t158806),(6,t158807)])
theorem t119589_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,0,6,10,7,4] [] [] t119589 = true := by
  dsimp only [t119589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158805_ok,t158806_ok,t158807_ok]
  decide +kernel
def t119588 : CertTree := (.branch false t158802 [(2,t158803),(8,t158804)])
theorem t119588_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,10,6,0,7,4] [] [] t119588 = true := by
  dsimp only [t119588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158802_ok,t158803_ok,t158804_ok]
  decide +kernel
def t119587 : CertTree := (.branch false t158799 [(2,t158800),(5,t158801)])
theorem t119587_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,9,6,10,7,4] [] [] t119587 = true := by
  dsimp only [t119587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158799_ok,t158800_ok,t158801_ok]
  decide +kernel
def t119586 : CertTree := (.branch false t158796 [(2,t158797),(6,t158798)])
theorem t119586_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,0,6,10,7,4] [] [] t119586 = true := by
  dsimp only [t119586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158796_ok,t158797_ok,t158798_ok]
  decide +kernel
def t119585 : CertTree := (.branch false t158793 [(2,t158794),(8,t158795)])
theorem t119585_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,10,6,0,7,4] [] [] t119585 = true := by
  dsimp only [t119585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158793_ok,t158794_ok,t158795_ok]
  decide +kernel
def t119584 : CertTree := (.conflictDup 6 8 8 10)
theorem t119584_ok : checkTreeNode 12 85 12 [1,2,0,10,5,7,11,6,8,9,4] [] [] t119584 = true := by
  decide +kernel
def t119583 : CertTree := (.conflictDup 1 3 9 11)
theorem t119583_ok : checkTreeNode 12 85 12 [1,2,11,10,5,7,0,6,8,9,4] [] [] t119583 = true := by
  decide +kernel
def t119582 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119582_ok : checkTreeNode 12 85 12 [1,2,0,10,5,7,0,6,8,9,4] [11] [] t119582 = true := by
  decide +kernel
def t119581 : CertTree := (.conflictDup 5 7 8 11)
theorem t119581_ok : checkTreeNode 12 85 12 [1,2,0,7,5,10,11,6,8,9,4] [] [] t119581 = true := by
  decide +kernel
def t119580 : CertTree := (.conflictDup 1 3 9 11)
theorem t119580_ok : checkTreeNode 12 85 12 [1,2,11,7,5,10,0,6,8,9,4] [] [] t119580 = true := by
  decide +kernel
def t119579 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119579_ok : checkTreeNode 12 85 12 [1,2,0,7,5,10,0,6,8,9,4] [11] [] t119579 = true := by
  decide +kernel
def t81925 : CertTree := (.conflictDup 4 6 7 9)
theorem t81925_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,8,6,9,7,4] [] [] t81925 = true := by
  decide +kernel
def t81924 : CertTree := (.conflictDup 3 5 7 9)
theorem t81924_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,8,6,9,7,4] [] [] t81924 = true := by
  decide +kernel
def t81923 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t81923_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,8,6,9,7,4] [] [] t81923 = true := by
  decide +kernel
def t81922 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81922_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,8,6,9,7,4] [10] [] t81922 = true := by
  decide +kernel
def t81921 : CertTree := (.conflictDup 6 8 8 10)
theorem t81921_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,10,6,9,7,4] [] [] t81921 = true := by
  decide +kernel
def t81920 : CertTree := (.conflictDup 3 5 7 9)
theorem t81920_ok : checkTreeNode 12 85 11 [1,2,0,10,5,8,0,6,9,7,4] [] [] t81920 = true := by
  decide +kernel
def t81919 : CertTree := (.conflictDup 0 3 4 6)
theorem t81919_ok : checkTreeNode 12 85 11 [1,2,10,0,5,8,0,6,9,7,4] [] [] t81919 = true := by
  decide +kernel
def t81918 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81918_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,0,6,9,7,4] [10] [] t81918 = true := by
  decide +kernel
def t81917 : CertTree := (.conflictDup 5 7 8 10)
theorem t81917_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,6,10,7,4] [] [] t81917 = true := by
  decide +kernel
def t81916 : CertTree := (.conflictDup 3 5 6 8)
theorem t81916_ok : checkTreeNode 12 85 11 [1,2,0,10,5,8,9,6,0,7,4] [] [] t81916 = true := by
  decide +kernel
def t81915 : CertTree := (.conflictDup 0 3 4 6)
theorem t81915_ok : checkTreeNode 12 85 11 [1,2,10,0,5,8,9,6,0,7,4] [] [] t81915 = true := by
  decide +kernel
def t81914 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81914_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,6,0,7,4] [10] [] t81914 = true := by
  decide +kernel
def t81913 : CertTree := (.advance 9 11 t119589)
theorem t81913_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,6,10,7,4] [] [] t81913 = true := by
  dsimp only [t81913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119589_ok]
  decide +kernel
def t81912 : CertTree := (.advance 9 11 t119588)
theorem t81912_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,10,6,0,7,4] [] [] t81912 = true := by
  dsimp only [t81912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119588_ok]
  decide +kernel
def t81911 : CertTree := (.conflictDup 0 3 4 6)
theorem t81911_ok : checkTreeNode 12 85 11 [1,2,10,9,5,8,0,6,0,7,4] [] [] t81911 = true := by
  decide +kernel
def t81910 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81910_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,6,0,7,4] [10] [] t81910 = true := by
  decide +kernel
def t81909 : CertTree := (.conflictDup 6 8 8 10)
theorem t81909_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,10,6,9,7,4] [] [] t81909 = true := by
  decide +kernel
def t81908 : CertTree := (.conflictDup 4 6 7 9)
theorem t81908_ok : checkTreeNode 12 85 11 [1,2,0,8,5,10,0,6,9,7,4] [] [] t81908 = true := by
  decide +kernel
def t81907 : CertTree := (.conflictDup 1 4 8 11)
theorem t81907_ok : checkTreeNode 12 85 11 [1,2,10,8,5,0,0,6,9,7,4] [] [] t81907 = true := by
  decide +kernel
def t81906 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81906_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,0,6,9,7,4] [10] [] t81906 = true := by
  decide +kernel
def t81905 : CertTree := (.advance 9 11 t119587)
theorem t81905_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,9,6,10,7,4] [] [] t81905 = true := by
  dsimp only [t81905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119587_ok]
  decide +kernel
def t81904 : CertTree := (.conflictDup 4 6 6 8)
theorem t81904_ok : checkTreeNode 12 85 11 [1,2,0,8,5,10,9,6,0,7,4] [] [] t81904 = true := by
  decide +kernel
def t81903 : CertTree := (.conflictDup 0 3 3 5)
theorem t81903_ok : checkTreeNode 12 85 11 [1,2,10,8,5,0,9,6,0,7,4] [] [] t81903 = true := by
  decide +kernel
def t81902 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t81902_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,9,6,0,7,4] [10] [] t81902 = true := by
  decide +kernel
def t81901 : CertTree := (.advance 9 11 t119586)
theorem t81901_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,0,6,10,7,4] [] [] t81901 = true := by
  dsimp only [t81901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119586_ok]
  decide +kernel
def t81900 : CertTree := (.advance 9 11 t119585)
theorem t81900_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,10,6,0,7,4] [] [] t81900 = true := by
  dsimp only [t81900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119585_ok]
  decide +kernel
def t81899 : CertTree := (.conflictDup 0 3 3 5)
theorem t81899_ok : checkTreeNode 12 85 11 [1,2,10,8,5,9,0,6,0,7,4] [] [] t81899 = true := by
  decide +kernel
def t81898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81898_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,0,6,0,7,4] [10] [] t81898 = true := by
  decide +kernel
def t81897 : CertTree := (.conflictDup 5 7 8 11)
theorem t81897_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,10,6,7,8,4] [] [] t81897 = true := by
  decide +kernel
def t81896 : CertTree := (.conflictDup 3 5 8 10)
theorem t81896_ok : checkTreeNode 12 85 11 [1,2,0,10,5,9,0,6,7,8,4] [] [] t81896 = true := by
  decide +kernel
def t81895 : CertTree := (.conflictDup 1 3 9 11)
theorem t81895_ok : checkTreeNode 12 85 11 [1,2,10,0,5,9,0,6,7,8,4] [] [] t81895 = true := by
  decide +kernel
def t81894 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81894_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,0,6,7,8,4] [10] [] t81894 = true := by
  decide +kernel
def t81893 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81893_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,10,6,7,8,4] [] [] t81893 = true := by
  decide +kernel
def t81892 : CertTree := (.conflictDup 4 6 8 10)
theorem t81892_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,0,6,7,8,4] [] [] t81892 = true := by
  decide +kernel
def t81891 : CertTree := (.conflictDup 1 3 9 11)
theorem t81891_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,0,6,7,8,4] [] [] t81891 = true := by
  decide +kernel
def t81890 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81890_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,0,6,7,8,4] [10] [] t81890 = true := by
  decide +kernel
def t81889 : CertTree := (.conflictDup 5 7 8 10)
theorem t81889_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,7,6,9,8,4] [] [] t81889 = true := by
  decide +kernel
def t81888 : CertTree := (.conflictDup 3 5 7 9)
theorem t81888_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,7,6,9,8,4] [] [] t81888 = true := by
  decide +kernel
def t81887 : CertTree := (.conflictDup 1 3 9 11)
theorem t81887_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,7,6,9,8,4] [] [] t81887 = true := by
  decide +kernel
def t81886 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81886_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,7,6,9,8,4] [10] [] t81886 = true := by
  decide +kernel
def t81885 : CertTree := (.conflictDup 5 8 8 11)
theorem t81885_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,7,6,10,8,4] [] [] t81885 = true := by
  decide +kernel
def t81884 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81884_ok : checkTreeNode 12 85 11 [1,2,0,10,5,9,7,6,0,8,4] [] [] t81884 = true := by
  decide +kernel
def t81883 : CertTree := (.conflictDup 1 3 9 11)
theorem t81883_ok : checkTreeNode 12 85 11 [1,2,10,0,5,9,7,6,0,8,4] [] [] t81883 = true := by
  decide +kernel
def t81882 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81882_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,7,6,0,8,4] [10] [] t81882 = true := by
  decide +kernel
def t81881 : CertTree := (.conflictDup 5 7 8 10)
theorem t81881_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,10,6,8,9,4] [] [] t81881 = true := by
  decide +kernel
def t81880 : CertTree := (.branch false t119582 [(2,t119583),(6,t119584)])
theorem t81880_ok : checkTreeNode 12 85 11 [1,2,0,10,5,7,0,6,8,9,4] [] [] t81880 = true := by
  dsimp only [t81880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119582_ok,t119583_ok,t119584_ok]
  decide +kernel
def t81879 : CertTree := (.conflictDup 0 3 9 11)
theorem t81879_ok : checkTreeNode 12 85 11 [1,2,10,0,5,7,0,6,8,9,4] [] [] t81879 = true := by
  decide +kernel
def t81878 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81878_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,0,6,8,9,4] [10] [] t81878 = true := by
  decide +kernel
def t81877 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t81877_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,8,6,10,9,4] [] [] t81877 = true := by
  decide +kernel
def t81876 : CertTree := (.conflictDup 3 5 5 7)
theorem t81876_ok : checkTreeNode 12 85 11 [1,2,0,10,5,7,8,6,0,9,4] [] [] t81876 = true := by
  decide +kernel
def t81875 : CertTree := (.conflictDup 0 3 9 11)
theorem t81875_ok : checkTreeNode 12 85 11 [1,2,10,0,5,7,8,6,0,9,4] [] [] t81875 = true := by
  decide +kernel
def t81874 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81874_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,8,6,0,9,4] [10] [] t81874 = true := by
  decide +kernel
def t81873 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81873_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,10,6,8,9,4] [] [] t81873 = true := by
  decide +kernel
def t81872 : CertTree := (.branch false t119579 [(2,t119580),(6,t119581)])
theorem t81872_ok : checkTreeNode 12 85 11 [1,2,0,7,5,10,0,6,8,9,4] [] [] t81872 = true := by
  dsimp only [t81872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119579_ok,t119580_ok,t119581_ok]
  decide +kernel
def t81871 : CertTree := (.conflictDup 0 3 9 11)
theorem t81871_ok : checkTreeNode 12 85 11 [1,2,10,7,5,0,0,6,8,9,4] [] [] t81871 = true := by
  decide +kernel
def t81870 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81870_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,0,6,8,9,4] [10] [] t81870 = true := by
  decide +kernel
def t46093 : CertTree := (.conflictDup 6 8 8 10)
theorem t46093_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,6,8,7,4] [] [] t46093 = true := by
  decide +kernel
def t46092 : CertTree := (.conflictDup 4 6 7 9)
theorem t46092_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,6,8,7,4] [] [] t46092 = true := by
  decide +kernel
def t46091 : CertTree := (.conflictDup 3 5 7 9)
theorem t46091_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,6,8,7,4] [] [] t46091 = true := by
  decide +kernel
def t46090 : CertTree := (.conflictDup 1 3 9 11)
theorem t46090_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,6,8,7,4] [] [] t46090 = true := by
  decide +kernel
def t46089 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46089_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,6,8,7,4] [9] [] t46089 = true := by
  decide +kernel
def t46088 : CertTree := (.branch false t81922 [(2,t81923),(3,t81924),(5,t81925)])
theorem t46088_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,6,9,7,4] [] [] t46088 = true := by
  dsimp only [t46088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81922_ok,t81923_ok,t81924_ok,t81925_ok]
  decide +kernel
def t46087 : CertTree := (.conflictDup 4 6 6 8)
theorem t46087_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,6,0,7,4] [] [] t46087 = true := by
  decide +kernel
def t46086 : CertTree := (.conflictDup 3 5 6 8)
theorem t46086_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,6,0,7,4] [] [] t46086 = true := by
  decide +kernel
def t46085 : CertTree := (.conflictDup 1 3 9 11)
theorem t46085_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,6,0,7,4] [] [] t46085 = true := by
  decide +kernel
def t46084 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46084_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,6,0,7,4] [9] [] t46084 = true := by
  decide +kernel
def t46083 : CertTree := (.branch false t81918 [(2,t81919),(3,t81920),(6,t81921)])
theorem t46083_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,6,9,7,4] [] [] t46083 = true := by
  dsimp only [t46083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81918_ok,t81919_ok,t81920_ok,t81921_ok]
  decide +kernel
def t46082 : CertTree := (.branch false t81914 [(2,t81915),(3,t81916),(8,t81917)])
theorem t46082_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,9,6,0,7,4] [] [] t46082 = true := by
  dsimp only [t46082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81914_ok,t81915_ok,t81916_ok,t81917_ok]
  decide +kernel
def t46081 : CertTree := (.branch false t81910 [(2,t81911),(6,t81912),(8,t81913)])
theorem t46081_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,0,6,0,7,4] [] [] t46081 = true := by
  dsimp only [t46081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81910_ok,t81911_ok,t81912_ok,t81913_ok]
  decide +kernel
def t46080 : CertTree := (.conflictDup 1 3 9 11)
theorem t46080_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,0,6,0,7,4] [] [] t46080 = true := by
  decide +kernel
def t46079 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46079_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,6,0,7,4] [9] [] t46079 = true := by
  decide +kernel
def t46078 : CertTree := (.branch false t81906 [(2,t81907),(5,t81908),(6,t81909)])
theorem t46078_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,6,9,7,4] [] [] t46078 = true := by
  dsimp only [t46078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81906_ok,t81907_ok,t81908_ok,t81909_ok]
  decide +kernel
def t46077 : CertTree := (.branch false t81902 [(2,t81903),(5,t81904),(8,t81905)])
theorem t46077_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,9,6,0,7,4] [] [] t46077 = true := by
  dsimp only [t46077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81902_ok,t81903_ok,t81904_ok,t81905_ok]
  decide +kernel
def t46076 : CertTree := (.branch false t81898 [(2,t81899),(6,t81900),(8,t81901)])
theorem t46076_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,0,6,0,7,4] [] [] t46076 = true := by
  dsimp only [t46076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81898_ok,t81899_ok,t81900_ok,t81901_ok]
  decide +kernel
def t46075 : CertTree := (.conflictDup 1 3 9 11)
theorem t46075_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,0,6,0,7,4] [] [] t46075 = true := by
  decide +kernel
def t46074 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t46074_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,6,0,7,4] [9] [] t46074 = true := by
  decide +kernel
def t46073 : CertTree := (.conflictDup 6 8 8 10)
theorem t46073_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,6,7,8,4] [] [] t46073 = true := by
  decide +kernel
def t46072 : CertTree := (.branch false t81894 [(2,t81895),(3,t81896),(6,t81897)])
theorem t46072_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,6,7,8,4] [] [] t46072 = true := by
  dsimp only [t46072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81894_ok,t81895_ok,t81896_ok,t81897_ok]
  decide +kernel
def t46071 : CertTree := (.branch false t81890 [(2,t81891),(5,t81892),(6,t81893)])
theorem t46071_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,6,7,8,4] [] [] t46071 = true := by
  dsimp only [t46071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81890_ok,t81891_ok,t81892_ok,t81893_ok]
  decide +kernel
def t46070 : CertTree := (.conflictDup 0 3 9 11)
theorem t46070_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,6,7,8,4] [] [] t46070 = true := by
  decide +kernel
def t46069 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46069_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,6,7,8,4] [9] [] t46069 = true := by
  decide +kernel
def t46068 : CertTree := (.branch false t81886 [(2,t81887),(3,t81888),(5,t81889)])
theorem t46068_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,6,9,8,4] [] [] t46068 = true := by
  dsimp only [t46068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81886_ok,t81887_ok,t81888_ok,t81889_ok]
  decide +kernel
def t46067 : CertTree := (.branch false t81882 [(2,t81883),(3,t81884),(8,t81885)])
theorem t46067_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,6,0,8,4] [] [] t46067 = true := by
  dsimp only [t46067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81882_ok,t81883_ok,t81884_ok,t81885_ok]
  decide +kernel
def t46066 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46066_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,6,0,8,4] [] [] t46066 = true := by
  decide +kernel
def t46065 : CertTree := (.conflictDup 0 3 9 11)
theorem t46065_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,6,0,8,4] [] [] t46065 = true := by
  decide +kernel
def t46064 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46064_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,6,0,8,4] [9] [] t46064 = true := by
  decide +kernel
def t46063 : CertTree := (.branch false t81878 [(2,t81879),(3,t81880),(6,t81881)])
theorem t46063_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,6,8,9,4] [] [] t46063 = true := by
  dsimp only [t46063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81878_ok,t81879_ok,t81880_ok,t81881_ok]
  decide +kernel
def t46062 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46062_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,9,6,8,0,4] [] [] t46062 = true := by
  decide +kernel
def t46061 : CertTree := (.conflictDup 3 5 7 9)
theorem t46061_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,0,6,8,0,4] [] [] t46061 = true := by
  decide +kernel
def t46060 : CertTree := (.conflictDup 0 3 4 6)
theorem t46060_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,0,6,8,0,4] [] [] t46060 = true := by
  decide +kernel
def t46059 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46059_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,6,8,0,4] [9] [] t46059 = true := by
  decide +kernel
def t46058 : CertTree := (.branch false t81874 [(2,t81875),(3,t81876),(8,t81877)])
theorem t46058_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,6,0,9,4] [] [] t46058 = true := by
  dsimp only [t46058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81874_ok,t81875_ok,t81876_ok,t81877_ok]
  decide +kernel
def t46057 : CertTree := (.conflictDup 5 7 7 9)
theorem t46057_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,6,9,0,4] [] [] t46057 = true := by
  decide +kernel
def t46056 : CertTree := (.conflictDup 3 5 6 8)
theorem t46056_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,8,6,0,0,4] [] [] t46056 = true := by
  decide +kernel
def t46055 : CertTree := (.conflictDup 0 3 4 6)
theorem t46055_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,8,6,0,0,4] [] [] t46055 = true := by
  decide +kernel
def t46054 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t46054_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,6,0,0,4] [9] [] t46054 = true := by
  decide +kernel
def t46053 : CertTree := (.conflictDup 3 5 9 11)
theorem t46053_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,6,0,9,4] [] [] t46053 = true := by
  decide +kernel
def t46052 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t46052_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,6,9,0,4] [] [] t46052 = true := by
  decide +kernel
def t46051 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46051_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,9,6,0,0,4] [] [] t46051 = true := by
  decide +kernel
def t46050 : CertTree := (.conflictDup 0 3 4 6)
theorem t46050_ok : checkTreeNode 12 85 10 [1,2,9,8,5,7,0,6,0,0,4] [] [] t46050 = true := by
  decide +kernel
def t46049 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46049_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,6,0,0,4] [9] [] t46049 = true := by
  decide +kernel
def t46048 : CertTree := (.branch false t81870 [(2,t81871),(5,t81872),(6,t81873)])
theorem t46048_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,6,8,9,4] [] [] t46048 = true := by
  dsimp only [t46048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81870_ok,t81871_ok,t81872_ok,t81873_ok]
  decide +kernel
def t46047 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46047_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,9,6,8,0,4] [] [] t46047 = true := by
  decide +kernel
def t46046 : CertTree := (.conflictDup 4 6 7 9)
theorem t46046_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,0,6,8,0,4] [] [] t46046 = true := by
  decide +kernel
def t46045 : CertTree := (.conflictDup 0 3 3 5)
theorem t46045_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,0,6,8,0,4] [] [] t46045 = true := by
  decide +kernel
def t46044 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t46044_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,6,8,0,4] [9] [] t46044 = true := by
  decide +kernel
def t23450 : CertTree := (.branch false t46089 [(2,t46090),(3,t46091),(5,t46092),(6,t46093)])
theorem t23450_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,8,7,4] [] [] t23450 = true := by
  dsimp only [t23450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46089_ok,t46090_ok,t46091_ok,t46092_ok,t46093_ok]
  decide +kernel
def t23449 : CertTree := (.branch false t46084 [(2,t46085),(3,t46086),(5,t46087),(8,t46088)])
theorem t23449_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,6,0,7,4] [] [] t23449 = true := by
  dsimp only [t23449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46084_ok,t46085_ok,t46086_ok,t46087_ok,t46088_ok]
  decide +kernel
def t23448 : CertTree := (.branch false t46079 [(2,t46080),(3,t46081),(6,t46082),(8,t46083)])
theorem t23448_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,6,0,7,4] [] [] t23448 = true := by
  dsimp only [t23448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46079_ok,t46080_ok,t46081_ok,t46082_ok,t46083_ok]
  decide +kernel
def t23447 : CertTree := (.branch false t46074 [(2,t46075),(5,t46076),(6,t46077),(8,t46078)])
theorem t23447_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,6,0,7,4] [] [] t23447 = true := by
  dsimp only [t23447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46074_ok,t46075_ok,t46076_ok,t46077_ok,t46078_ok]
  decide +kernel
def t23446 : CertTree := (.conflictDup 0 3 9 11)
theorem t23446_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,6,0,7,4] [] [] t23446 = true := by
  decide +kernel
def t23445 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23445_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,0,7,4] [8] [] t23445 = true := by
  decide +kernel
def t23444 : CertTree := (.branch false t46069 [(2,t46070),(3,t46071),(5,t46072),(6,t46073)])
theorem t23444_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,7,8,4] [] [] t23444 = true := by
  dsimp only [t23444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46069_ok,t46070_ok,t46071_ok,t46072_ok,t46073_ok]
  decide +kernel
def t23443 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23443_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,6,7,0,4] [] [] t23443 = true := by
  decide +kernel
def t23442 : CertTree := (.conflictDup 4 6 7 9)
theorem t23442_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,6,7,0,4] [] [] t23442 = true := by
  decide +kernel
def t23441 : CertTree := (.conflictDup 3 5 7 9)
theorem t23441_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,6,7,0,4] [] [] t23441 = true := by
  decide +kernel
def t23440 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t23440_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,6,7,0,4] [] [] t23440 = true := by
  decide +kernel
def t23439 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t23439_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,7,0,4] [8] [] t23439 = true := by
  decide +kernel
def t23438 : CertTree := (.branch false t46064 [(2,t46065),(3,t46066),(5,t46067),(8,t46068)])
theorem t23438_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,6,0,8,4] [] [] t23438 = true := by
  dsimp only [t23438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46064_ok,t46065_ok,t46066_ok,t46067_ok,t46068_ok]
  decide +kernel
def t23437 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23437_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,6,8,0,4] [] [] t23437 = true := by
  decide +kernel
def t23436 : CertTree := (.conflictDup 4 6 6 8)
theorem t23436_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,7,6,0,0,4] [] [] t23436 = true := by
  decide +kernel
def t23435 : CertTree := (.conflictDup 3 5 6 8)
theorem t23435_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,7,6,0,0,4] [] [] t23435 = true := by
  decide +kernel
def t23434 : CertTree := (.dual 11 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0xba64a503c63142108),(1,p 0xb9294863182108)] [])
theorem t23434_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,7,6,0,0,4] [] [] t23434 = true := by
  decide +kernel
def t23433 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23433_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,6,0,0,4] [8] [] t23433 = true := by
  decide +kernel
def t23432 : CertTree := (.conflictDup 4 6 9 11)
theorem t23432_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,6,0,8,4] [] [] t23432 = true := by
  decide +kernel
def t23431 : CertTree := (.branch false t46059 [(2,t46060),(3,t46061),(6,t46062),(9,t46063)])
theorem t23431_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,6,8,0,4] [] [] t23431 = true := by
  dsimp only [t23431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46059_ok,t46060_ok,t46061_ok,t46062_ok,t46063_ok]
  decide +kernel
def t23430 : CertTree := (.branch false t46054 [(2,t46055),(3,t46056),(8,t46057),(9,t46058)])
theorem t23430_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,8,6,0,0,4] [] [] t23430 = true := by
  dsimp only [t23430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46054_ok,t46055_ok,t46056_ok,t46057_ok,t46058_ok]
  decide +kernel
def t23429 : CertTree := (.branch false t46049 [(2,t46050),(6,t46051),(8,t46052),(9,t46053)])
theorem t23429_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,0,6,0,0,4] [] [] t23429 = true := by
  dsimp only [t23429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46049_ok,t46050_ok,t46051_ok,t46052_ok,t46053_ok]
  decide +kernel
def t23428 : CertTree := (.dual 9999 [(833,p 0x175cb4a0992730839468c41852082902),(1667,p 0xb92948739c2108),(1667,p 0x5494a439ce)] [])
theorem t23428_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,0,6,0,0,4] [] [] t23428 = true := by
  decide +kernel
def t23427 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23427_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,6,0,0,4] [8] [] t23427 = true := by
  decide +kernel
def t23426 : CertTree := (.conflictDup 3 5 9 11)
theorem t23426_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,6,0,8,4] [] [] t23426 = true := by
  decide +kernel
def t23425 : CertTree := (.branch false t46044 [(2,t46045),(5,t46046),(6,t46047),(9,t46048)])
theorem t23425_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,6,8,0,4] [] [] t23425 = true := by
  dsimp only [t23425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46044_ok,t46045_ok,t46046_ok,t46047_ok,t46048_ok]
  decide +kernel
def t23424 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23424_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,8,6,0,0,4] [] [] t23424 = true := by
  decide +kernel
def t23423 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t23423_ok : checkTreeNode 12 85 9 [1,2,0,7,5,8,0,6,0,0,4] [] [] t23423 = true := by
  decide +kernel
def t23422 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t23422_ok : checkTreeNode 12 85 9 [1,2,8,7,5,0,0,6,0,0,4] [] [] t23422 = true := by
  decide +kernel
def t23421 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23421_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,6,0,0,4] [8] [] t23421 = true := by
  decide +kernel
def t11280 : CertTree := (.branch false t23445 [(2,t23446),(3,t23447),(5,t23448),(6,t23449),(8,t23450)])
theorem t11280_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,0,7,4] [] [] t11280 = true := by
  dsimp only [t11280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23445_ok,t23446_ok,t23447_ok,t23448_ok,t23449_ok,t23450_ok]
  decide +kernel
def t11279 : CertTree := (.branch false t23439 [(2,t23440),(3,t23441),(5,t23442),(6,t23443),(9,t23444)])
theorem t11279_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,7,0,4] [] [] t11279 = true := by
  dsimp only [t11279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23439_ok,t23440_ok,t23441_ok,t23442_ok,t23443_ok,t23444_ok]
  decide +kernel
def t11278 : CertTree := (.branch false t23433 [(2,t23434),(3,t23435),(5,t23436),(8,t23437),(9,t23438)])
theorem t11278_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,6,0,0,4] [] [] t11278 = true := by
  dsimp only [t11278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23433_ok,t23434_ok,t23435_ok,t23436_ok,t23437_ok,t23438_ok]
  decide +kernel
def t11277 : CertTree := (.branch false t23427 [(2,t23428),(3,t23429),(6,t23430),(8,t23431),(9,t23432)])
theorem t11277_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,6,0,0,4] [] [] t11277 = true := by
  dsimp only [t11277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23427_ok,t23428_ok,t23429_ok,t23430_ok,t23431_ok,t23432_ok]
  decide +kernel
def t11276 : CertTree := (.branch false t23421 [(2,t23422),(5,t23423),(6,t23424),(8,t23425),(9,t23426)])
theorem t11276_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,6,0,0,4] [] [] t11276 = true := by
  dsimp only [t11276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23421_ok,t23422_ok,t23423_ok,t23424_ok,t23425_ok,t23426_ok]
  decide +kernel
def t11275 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x1525291e318c)] [])
theorem t11275_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,6,0,0,4] [] [] t11275 = true := by
  decide +kernel
def t11274 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t11274_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,0,0,4] [7] [] t11274 = true := by
  decide +kernel
def t4561 : CertTree := (.branch false t11274 [(2,t11275),(3,t11276),(5,t11277),(6,t11278),(8,t11279),(9,t11280)])
theorem t4561_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,6,0,0,4] [] [] t4561 = true := by
  dsimp only [t4561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11274_ok,t11275_ok,t11276_ok,t11277_ok,t11278_ok,t11279_ok,t11280_ok]
  decide +kernel
end Pure12L85
