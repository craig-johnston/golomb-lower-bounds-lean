import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210819 : CertTree := (.conflictDup 0 3 8 11)
theorem t210819_ok : checkTreeNode 12 85 17 [2,1,16,6,5,9,13,10,7,8,4] [] [] t210819 = true := by
  decide +kernel
def t210818 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210818_ok : checkTreeNode 12 85 17 [2,1,0,6,5,9,13,10,7,8,4] [16] [] t210818 = true := by
  decide +kernel
def t209947 : CertTree := (.branch false t210818 [(2,t210819)])
theorem t209947_ok : checkTreeNode 12 85 16 [2,1,0,6,5,9,13,10,7,8,4] [] [] t209947 = true := by
  dsimp only [t209947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210818_ok,t210819_ok]
  decide +kernel
def t207074 : CertTree := (.advance 8 10 t209947)
theorem t207074_ok : checkTreeNode 12 85 15 [2,1,0,6,5,9,13,10,7,8,4] [] [] t207074 = true := by
  dsimp only [t207074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209947_ok]
  decide +kernel
def t198749 : CertTree := (.conflictDup 5 7 8 11)
theorem t198749_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,13,10,7,8,4] [] [] t198749 = true := by
  decide +kernel
def t198748 : CertTree := (.conflictDup 0 4 7 10)
theorem t198748_ok : checkTreeNode 12 85 14 [2,1,13,9,5,6,0,10,7,8,4] [] [] t198748 = true := by
  decide +kernel
def t198747 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198747_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,0,10,7,8,4] [13] [] t198747 = true := by
  decide +kernel
def t198746 : CertTree := (.conflictDup 3 6 7 9)
theorem t198746_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,10,13,7,8,4] [] [] t198746 = true := by
  decide +kernel
def t198745 : CertTree := (.conflictDup 0 3 5 7)
theorem t198745_ok : checkTreeNode 12 85 14 [2,1,13,9,5,6,10,0,7,8,4] [] [] t198745 = true := by
  decide +kernel
def t198744 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198744_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,10,0,7,8,4] [13] [] t198744 = true := by
  decide +kernel
def t198743 : CertTree := (.conflictDup 3 6 6 8)
theorem t198743_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,13,7,10,8,4] [] [] t198743 = true := by
  decide +kernel
def t198742 : CertTree := (.conflictDup 2 4 8 11)
theorem t198742_ok : checkTreeNode 12 85 14 [2,1,13,9,5,6,0,7,10,8,4] [] [] t198742 = true := by
  decide +kernel
def t198741 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198741_ok : checkTreeNode 12 85 14 [2,1,0,9,5,6,0,7,10,8,4] [13] [] t198741 = true := by
  decide +kernel
def t198740 : CertTree := (.advance 4 6 t207074)
theorem t198740_ok : checkTreeNode 12 85 14 [2,1,0,6,5,9,13,10,7,8,4] [] [] t198740 = true := by
  dsimp only [t198740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207074_ok]
  decide +kernel
def t198739 : CertTree := (.conflictDup 2 4 8 11)
theorem t198739_ok : checkTreeNode 12 85 14 [2,1,13,6,5,9,0,10,7,8,4] [] [] t198739 = true := by
  decide +kernel
def t198738 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198738_ok : checkTreeNode 12 85 14 [2,1,0,6,5,9,0,10,7,8,4] [13] [] t198738 = true := by
  decide +kernel
def t180225 : CertTree := (.branch false t198747 [(2,t198748),(6,t198749)])
theorem t180225_ok : checkTreeNode 12 85 13 [2,1,0,9,5,6,0,10,7,8,4] [] [] t180225 = true := by
  dsimp only [t180225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198747_ok,t198748_ok,t198749_ok]
  decide +kernel
def t180224 : CertTree := (.branch false t198744 [(2,t198745),(7,t198746)])
theorem t180224_ok : checkTreeNode 12 85 13 [2,1,0,9,5,6,10,0,7,8,4] [] [] t180224 = true := by
  dsimp only [t180224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198744_ok,t198745_ok,t198746_ok]
  decide +kernel
def t180223 : CertTree := (.branch false t198741 [(2,t198742),(6,t198743)])
theorem t180223_ok : checkTreeNode 12 85 13 [2,1,0,9,5,6,0,7,10,8,4] [] [] t180223 = true := by
  dsimp only [t180223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198741_ok,t198742_ok,t198743_ok]
  decide +kernel
def t180222 : CertTree := (.branch false t198738 [(2,t198739),(6,t198740)])
theorem t180222_ok : checkTreeNode 12 85 13 [2,1,0,6,5,9,0,10,7,8,4] [] [] t180222 = true := by
  dsimp only [t180222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198738_ok,t198739_ok,t198740_ok]
  decide +kernel
def t180221 : CertTree := (.conflictDup 6 8 8 11)
theorem t180221_ok : checkTreeNode 12 85 13 [2,1,0,6,5,10,8,12,7,9,4] [] [] t180221 = true := by
  decide +kernel
def t180220 : CertTree := (.conflictDup 1 3 9 11)
theorem t180220_ok : checkTreeNode 12 85 13 [2,1,12,6,5,10,8,0,7,9,4] [] [] t180220 = true := by
  decide +kernel
def t180219 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180219_ok : checkTreeNode 12 85 13 [2,1,0,6,5,10,8,0,7,9,4] [12] [] t180219 = true := by
  decide +kernel
def t148531 : CertTree := (.advance 9 11 t180225)
theorem t148531_ok : checkTreeNode 12 85 12 [2,1,0,9,5,6,0,10,7,8,4] [] [] t148531 = true := by
  dsimp only [t148531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180225_ok]
  decide +kernel
def t148530 : CertTree := (.advance 9 11 t180224)
theorem t148530_ok : checkTreeNode 12 85 12 [2,1,0,9,5,6,10,0,7,8,4] [] [] t148530 = true := by
  dsimp only [t148530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180224_ok]
  decide +kernel
def t148529 : CertTree := (.advance 9 11 t180223)
theorem t148529_ok : checkTreeNode 12 85 12 [2,1,0,9,5,6,0,7,10,8,4] [] [] t148529 = true := by
  dsimp only [t148529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180223_ok]
  decide +kernel
def t148528 : CertTree := (.advance 9 11 t180222)
theorem t148528_ok : checkTreeNode 12 85 12 [2,1,0,6,5,9,0,10,7,8,4] [] [] t148528 = true := by
  dsimp only [t148528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180222_ok]
  decide +kernel
def t148527 : CertTree := (.branch false t180219 [(2,t180220),(7,t180221)])
theorem t148527_ok : checkTreeNode 12 85 12 [2,1,0,6,5,10,8,0,7,9,4] [] [] t148527 = true := by
  dsimp only [t148527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180219_ok,t180220_ok,t180221_ok]
  decide +kernel
def t108941 : CertTree := (.conflictDup 6 8 8 11)
theorem t108941_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,10,9,7,8,4] [] [] t108941 = true := by
  decide +kernel
def t108940 : CertTree := (.conflictDup 3 5 8 10)
theorem t108940_ok : checkTreeNode 12 85 11 [2,1,0,10,5,6,0,9,7,8,4] [] [] t108940 = true := by
  decide +kernel
def t108939 : CertTree := (.conflictDup 1 3 4 6)
theorem t108939_ok : checkTreeNode 12 85 11 [2,1,10,0,5,6,0,9,7,8,4] [] [] t108939 = true := by
  decide +kernel
def t108938 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108938_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,0,9,7,8,4] [10] [] t108938 = true := by
  decide +kernel
def t108937 : CertTree := (.advance 4 6 t148531)
theorem t108937_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,0,10,7,8,4] [] [] t108937 = true := by
  dsimp only [t108937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148531_ok]
  decide +kernel
def t108936 : CertTree := (.advance 4 6 t148530)
theorem t108936_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,10,0,7,8,4] [] [] t108936 = true := by
  dsimp only [t108936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148530_ok]
  decide +kernel
def t108935 : CertTree := (.conflictDup 2 4 8 11)
theorem t108935_ok : checkTreeNode 12 85 11 [2,1,10,9,5,6,0,0,7,8,4] [] [] t108935 = true := by
  decide +kernel
def t108934 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108934_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,0,0,7,8,4] [10] [] t108934 = true := by
  decide +kernel
def t108933 : CertTree := (.conflictDup 5 7 8 10)
theorem t108933_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,10,8,7,9,4] [] [] t108933 = true := by
  decide +kernel
def t108932 : CertTree := (.conflictDup 3 5 7 9)
theorem t108932_ok : checkTreeNode 12 85 11 [2,1,0,10,5,6,0,8,7,9,4] [] [] t108932 = true := by
  decide +kernel
def t108931 : CertTree := (.conflictDup 0 3 9 11)
theorem t108931_ok : checkTreeNode 12 85 11 [2,1,10,0,5,6,0,8,7,9,4] [] [] t108931 = true := by
  decide +kernel
def t108930 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108930_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,0,8,7,9,4] [10] [] t108930 = true := by
  decide +kernel
def t108929 : CertTree := (.conflictDup 4 7 8 11)
theorem t108929_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,10,7,9,8,4] [] [] t108929 = true := by
  decide +kernel
def t108928 : CertTree := (.conflictDup 3 6 8 11)
theorem t108928_ok : checkTreeNode 12 85 11 [2,1,0,10,5,6,0,7,9,8,4] [] [] t108928 = true := by
  decide +kernel
def t108927 : CertTree := (.conflictDup 1 3 4 6)
theorem t108927_ok : checkTreeNode 12 85 11 [2,1,10,0,5,6,0,7,9,8,4] [] [] t108927 = true := by
  decide +kernel
def t108926 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108926_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,0,7,9,8,4] [10] [] t108926 = true := by
  decide +kernel
def t108925 : CertTree := (.conflictDup 5 8 8 11)
theorem t108925_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,9,7,10,8,4] [] [] t108925 = true := by
  decide +kernel
def t108924 : CertTree := (.conflictDup 3 5 5 7)
theorem t108924_ok : checkTreeNode 12 85 11 [2,1,0,10,5,6,9,7,0,8,4] [] [] t108924 = true := by
  decide +kernel
def t108923 : CertTree := (.conflictDup 1 3 4 6)
theorem t108923_ok : checkTreeNode 12 85 11 [2,1,10,0,5,6,9,7,0,8,4] [] [] t108923 = true := by
  decide +kernel
def t108922 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t108922_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,9,7,0,8,4] [10] [] t108922 = true := by
  decide +kernel
def t108921 : CertTree := (.advance 4 6 t148529)
theorem t108921_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,0,7,10,8,4] [] [] t108921 = true := by
  dsimp only [t108921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148529_ok]
  decide +kernel
def t108920 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t108920_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,10,7,0,8,4] [] [] t108920 = true := by
  decide +kernel
def t108919 : CertTree := (.conflictDup 1 3 4 6)
theorem t108919_ok : checkTreeNode 12 85 11 [2,1,10,9,5,6,0,7,0,8,4] [] [] t108919 = true := by
  decide +kernel
def t108918 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108918_ok : checkTreeNode 12 85 11 [2,1,0,9,5,6,0,7,0,8,4] [10] [] t108918 = true := by
  decide +kernel
def t108917 : CertTree := (.conflictDup 4 7 8 11)
theorem t108917_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,10,7,8,9,4] [] [] t108917 = true := by
  decide +kernel
def t108916 : CertTree := (.conflictDup 3 6 8 11)
theorem t108916_ok : checkTreeNode 12 85 11 [2,1,0,10,5,6,0,7,8,9,4] [] [] t108916 = true := by
  decide +kernel
def t108915 : CertTree := (.conflictDup 0 3 9 11)
theorem t108915_ok : checkTreeNode 12 85 11 [2,1,10,0,5,6,0,7,8,9,4] [] [] t108915 = true := by
  decide +kernel
def t108914 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108914_ok : checkTreeNode 12 85 11 [2,1,0,0,5,6,0,7,8,9,4] [10] [] t108914 = true := by
  decide +kernel
def t108913 : CertTree := (.conflictDup 6 8 8 11)
theorem t108913_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,10,9,7,8,4] [] [] t108913 = true := by
  decide +kernel
def t108912 : CertTree := (.conflictDup 4 6 8 10)
theorem t108912_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,0,9,7,8,4] [] [] t108912 = true := by
  decide +kernel
def t108911 : CertTree := (.conflictDup 0 4 8 11)
theorem t108911_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,0,9,7,8,4] [] [] t108911 = true := by
  decide +kernel
def t108910 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108910_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,0,9,7,8,4] [10] [] t108910 = true := by
  decide +kernel
def t108909 : CertTree := (.conflictDup 6 8 8 11)
theorem t108909_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,9,10,7,8,4] [] [] t108909 = true := by
  decide +kernel
def t108908 : CertTree := (.conflictDup 5 7 8 11)
theorem t108908_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,9,0,7,8,4] [] [] t108908 = true := by
  decide +kernel
def t108907 : CertTree := (.conflictDup 0 4 8 11)
theorem t108907_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,9,0,7,8,4] [] [] t108907 = true := by
  decide +kernel
def t108906 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108906_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,9,0,7,8,4] [10] [] t108906 = true := by
  decide +kernel
def t108905 : CertTree := (.advance 3 5 t148528)
theorem t108905_ok : checkTreeNode 12 85 11 [2,1,0,6,5,9,0,10,7,8,4] [] [] t108905 = true := by
  dsimp only [t108905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148528_ok]
  decide +kernel
def t108904 : CertTree := (.conflictDup 5 7 8 11)
theorem t108904_ok : checkTreeNode 12 85 11 [2,1,0,6,5,9,10,0,7,8,4] [] [] t108904 = true := by
  decide +kernel
def t108903 : CertTree := (.conflictDup 0 4 8 11)
theorem t108903_ok : checkTreeNode 12 85 11 [2,1,10,6,5,9,0,0,7,8,4] [] [] t108903 = true := by
  decide +kernel
def t108902 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108902_ok : checkTreeNode 12 85 11 [2,1,0,6,5,9,0,0,7,8,4] [10] [] t108902 = true := by
  decide +kernel
def t108901 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t108901_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,10,8,7,9,4] [] [] t108901 = true := by
  decide +kernel
def t108900 : CertTree := (.conflictDup 4 6 7 9)
theorem t108900_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,0,8,7,9,4] [] [] t108900 = true := by
  decide +kernel
def t108899 : CertTree := (.conflictDup 0 3 9 11)
theorem t108899_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,0,8,7,9,4] [] [] t108899 = true := by
  decide +kernel
def t108898 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108898_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,0,8,7,9,4] [10] [] t108898 = true := by
  decide +kernel
def t108897 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t108897_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,8,10,7,9,4] [] [] t108897 = true := by
  decide +kernel
def t108896 : CertTree := (.advance 3 5 t148527)
theorem t108896_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,8,0,7,9,4] [] [] t108896 = true := by
  dsimp only [t108896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148527_ok]
  decide +kernel
def t108895 : CertTree := (.conflictDup 0 3 9 11)
theorem t108895_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,8,0,7,9,4] [] [] t108895 = true := by
  decide +kernel
def t108894 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108894_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,8,0,7,9,4] [10] [] t108894 = true := by
  decide +kernel
def t108893 : CertTree := (.conflictDup 6 8 8 10)
theorem t108893_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,10,7,9,8,4] [] [] t108893 = true := by
  decide +kernel
def t108892 : CertTree := (.conflictDup 3 6 8 11)
theorem t108892_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,0,7,9,8,4] [] [] t108892 = true := by
  decide +kernel
def t108891 : CertTree := (.conflictDup 2 5 8 11)
theorem t108891_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,0,7,9,8,4] [] [] t108891 = true := by
  decide +kernel
def t108890 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108890_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,0,7,9,8,4] [10] [] t108890 = true := by
  decide +kernel
def t108889 : CertTree := (.conflictDup 6 8 8 10)
theorem t108889_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,7,10,9,8,4] [] [] t108889 = true := by
  decide +kernel
def t108888 : CertTree := (.conflictDup 3 6 8 11)
theorem t108888_ok : checkTreeNode 12 85 11 [2,1,0,6,5,10,7,0,9,8,4] [] [] t108888 = true := by
  decide +kernel
def t108887 : CertTree := (.conflictDup 2 5 8 11)
theorem t108887_ok : checkTreeNode 12 85 11 [2,1,10,6,5,0,7,0,9,8,4] [] [] t108887 = true := by
  decide +kernel
def t108886 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108886_ok : checkTreeNode 12 85 11 [2,1,0,6,5,0,7,0,9,8,4] [10] [] t108886 = true := by
  decide +kernel
def t70956 : CertTree := (.branch false t108938 [(2,t108939),(3,t108940),(6,t108941)])
theorem t70956_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,9,7,8,4] [] [] t70956 = true := by
  dsimp only [t70956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108938_ok,t108939_ok,t108940_ok,t108941_ok]
  decide +kernel
def t70955 : CertTree := (.conflictDup 5 7 8 10)
theorem t70955_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,9,0,7,8,4] [] [] t70955 = true := by
  decide +kernel
def t70954 : CertTree := (.branch false t108934 [(2,t108935),(6,t108936),(7,t108937)])
theorem t70954_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,0,0,7,8,4] [] [] t70954 = true := by
  dsimp only [t70954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108934_ok,t108935_ok,t108936_ok,t108937_ok]
  decide +kernel
def t70953 : CertTree := (.conflictDup 0 3 9 11)
theorem t70953_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,0,0,7,8,4] [] [] t70953 = true := by
  decide +kernel
def t70952 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t70952_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,0,7,8,4] [9] [] t70952 = true := by
  decide +kernel
def t70951 : CertTree := (.branch false t108930 [(2,t108931),(3,t108932),(6,t108933)])
theorem t70951_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,8,7,9,4] [] [] t70951 = true := by
  dsimp only [t70951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108930_ok,t108931_ok,t108932_ok,t108933_ok]
  decide +kernel
def t70950 : CertTree := (.conflictDup 5 7 7 9)
theorem t70950_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,9,8,7,0,4] [] [] t70950 = true := by
  decide +kernel
def t70949 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t70949_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,0,8,7,0,4] [] [] t70949 = true := by
  decide +kernel
def t70948 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t70948_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,0,8,7,0,4] [] [] t70948 = true := by
  decide +kernel
def t70947 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t70947_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,8,7,0,4] [9] [] t70947 = true := by
  decide +kernel
def t70946 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t70946_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,8,0,7,9,4] [] [] t70946 = true := by
  decide +kernel
def t70945 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t70945_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,8,9,7,0,4] [] [] t70945 = true := by
  decide +kernel
def t70944 : CertTree := (.conflictDup 3 5 5 7)
theorem t70944_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,8,0,7,0,4] [] [] t70944 = true := by
  decide +kernel
def t70943 : CertTree := (.dual 9998 [(714,p 0xb96a4972d0712830841478c41852082902),(2143,p 0x16a5084202108)] [])
theorem t70943_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,8,0,7,0,4] [] [] t70943 = true := by
  decide +kernel
def t70942 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70942_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,8,0,7,0,4] [9] [] t70942 = true := by
  decide +kernel
def t70941 : CertTree := (.conflictDup 3 5 9 11)
theorem t70941_ok : checkTreeNode 12 85 10 [2,1,0,8,5,6,0,0,7,9,4] [] [] t70941 = true := by
  decide +kernel
def t70940 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t70940_ok : checkTreeNode 12 85 10 [2,1,0,8,5,6,0,9,7,0,4] [] [] t70940 = true := by
  decide +kernel
def t70939 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t70939_ok : checkTreeNode 12 85 10 [2,1,0,8,5,6,9,0,7,0,4] [] [] t70939 = true := by
  decide +kernel
def t70938 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t70938_ok : checkTreeNode 12 85 10 [2,1,9,8,5,6,0,0,7,0,4] [] [] t70938 = true := by
  decide +kernel
def t70937 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t70937_ok : checkTreeNode 12 85 10 [2,1,0,8,5,6,0,0,7,0,4] [9] [] t70937 = true := by
  decide +kernel
def t70936 : CertTree := (.branch false t108926 [(2,t108927),(3,t108928),(6,t108929)])
theorem t70936_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,7,9,8,4] [] [] t70936 = true := by
  dsimp only [t70936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108926_ok,t108927_ok,t108928_ok,t108929_ok]
  decide +kernel
def t70935 : CertTree := (.branch false t108922 [(2,t108923),(3,t108924),(8,t108925)])
theorem t70935_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,9,7,0,8,4] [] [] t70935 = true := by
  dsimp only [t70935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108922_ok,t108923_ok,t108924_ok,t108925_ok]
  decide +kernel
def t70934 : CertTree := (.branch false t108918 [(2,t108919),(6,t108920),(8,t108921)])
theorem t70934_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,0,7,0,8,4] [] [] t70934 = true := by
  dsimp only [t70934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108918_ok,t108919_ok,t108920_ok,t108921_ok]
  decide +kernel
def t70933 : CertTree := (.conflictDup 0 3 9 11)
theorem t70933_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,0,7,0,8,4] [] [] t70933 = true := by
  decide +kernel
def t70932 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70932_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,7,0,8,4] [9] [] t70932 = true := by
  decide +kernel
def t70931 : CertTree := (.branch false t108914 [(2,t108915),(3,t108916),(6,t108917)])
theorem t70931_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,7,8,9,4] [] [] t70931 = true := by
  dsimp only [t70931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108914_ok,t108915_ok,t108916_ok,t108917_ok]
  decide +kernel
def t70930 : CertTree := (.conflictDup 5 7 7 9)
theorem t70930_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,9,7,8,0,4] [] [] t70930 = true := by
  decide +kernel
def t70929 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t70929_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,0,7,8,0,4] [] [] t70929 = true := by
  decide +kernel
def t70928 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t70928_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,0,7,8,0,4] [] [] t70928 = true := by
  decide +kernel
def t70927 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t70927_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,0,7,8,0,4] [9] [] t70927 = true := by
  decide +kernel
def t70926 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t70926_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,0,9,8,4] [] [] t70926 = true := by
  decide +kernel
def t70925 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t70925_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,9,0,8,4] [] [] t70925 = true := by
  decide +kernel
def t70924 : CertTree := (.dual 9999 [(476,p 0x5d72d0716830a4144a083c718838c2),(953,p 0xba2420e1c318818c2)] [])
theorem t70924_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,7,0,0,8,4] [] [] t70924 = true := by
  decide +kernel
def t70923 : CertTree := (.conflictDup 0 3 9 11)
theorem t70923_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,7,0,0,8,4] [] [] t70923 = true := by
  decide +kernel
def t70922 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70922_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,0,0,8,4] [9] [] t70922 = true := by
  decide +kernel
def t70921 : CertTree := (.conflictDup 5 7 9 11)
theorem t70921_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,0,8,9,4] [] [] t70921 = true := by
  decide +kernel
def t70920 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t70920_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,9,8,0,4] [] [] t70920 = true := by
  decide +kernel
def t70919 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t70919_ok : checkTreeNode 12 85 10 [2,1,0,9,5,6,7,0,8,0,4] [] [] t70919 = true := by
  decide +kernel
def t70918 : CertTree := (.dual 9998 [(714,p 0xb96a4972d0712830841478c41852082902),(2143,p 0x16a5084202108)] [])
theorem t70918_ok : checkTreeNode 12 85 10 [2,1,9,0,5,6,7,0,8,0,4] [] [] t70918 = true := by
  decide +kernel
def t70917 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70917_ok : checkTreeNode 12 85 10 [2,1,0,0,5,6,7,0,8,0,4] [9] [] t70917 = true := by
  decide +kernel
def t70916 : CertTree := (.branch false t108910 [(2,t108911),(5,t108912),(6,t108913)])
theorem t70916_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,9,7,8,4] [] [] t70916 = true := by
  dsimp only [t70916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108910_ok,t108911_ok,t108912_ok,t108913_ok]
  decide +kernel
def t70915 : CertTree := (.branch false t108906 [(2,t108907),(5,t108908),(7,t108909)])
theorem t70915_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,9,0,7,8,4] [] [] t70915 = true := by
  dsimp only [t70915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108906_ok,t108907_ok,t108908_ok,t108909_ok]
  decide +kernel
def t70914 : CertTree := (.branch false t108902 [(2,t108903),(6,t108904),(7,t108905)])
theorem t70914_ok : checkTreeNode 12 85 10 [2,1,0,6,5,9,0,0,7,8,4] [] [] t70914 = true := by
  dsimp only [t70914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108902_ok,t108903_ok,t108904_ok,t108905_ok]
  decide +kernel
def t70913 : CertTree := (.conflictDup 0 3 9 11)
theorem t70913_ok : checkTreeNode 12 85 10 [2,1,9,6,5,0,0,0,7,8,4] [] [] t70913 = true := by
  decide +kernel
def t70912 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t70912_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,0,7,8,4] [9] [] t70912 = true := by
  decide +kernel
def t70911 : CertTree := (.branch false t108898 [(2,t108899),(5,t108900),(6,t108901)])
theorem t70911_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,8,7,9,4] [] [] t70911 = true := by
  dsimp only [t70911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108898_ok,t108899_ok,t108900_ok,t108901_ok]
  decide +kernel
def t70910 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70910_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,9,8,7,0,4] [] [] t70910 = true := by
  decide +kernel
def t70909 : CertTree := (.dual 10000 [(741,p 0xb96a48b520a92730839439c82c518828c2),(370,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t70909_ok : checkTreeNode 12 85 10 [2,1,0,6,5,9,0,8,7,0,4] [] [] t70909 = true := by
  decide +kernel
def t70908 : CertTree := (.conflictDup 2 4 7 9)
theorem t70908_ok : checkTreeNode 12 85 10 [2,1,9,6,5,0,0,8,7,0,4] [] [] t70908 = true := by
  decide +kernel
def t70907 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t70907_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,8,7,0,4] [9] [] t70907 = true := by
  decide +kernel
def t70906 : CertTree := (.branch false t108894 [(2,t108895),(5,t108896),(7,t108897)])
theorem t70906_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,8,0,7,9,4] [] [] t70906 = true := by
  dsimp only [t70906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108894_ok,t108895_ok,t108896_ok,t108897_ok]
  decide +kernel
def t70905 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70905_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,8,9,7,0,4] [] [] t70905 = true := by
  decide +kernel
def t70904 : CertTree := (.dual 10000 [(741,p 0x5cb524b948389418420a2c518828c2),(370,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t70904_ok : checkTreeNode 12 85 10 [2,1,0,6,5,9,8,0,7,0,4] [] [] t70904 = true := by
  decide +kernel
def t70903 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t70903_ok : checkTreeNode 12 85 10 [2,1,9,6,5,0,8,0,7,0,4] [] [] t70903 = true := by
  decide +kernel
def t70902 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70902_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,8,0,7,0,4] [9] [] t70902 = true := by
  decide +kernel
def t70901 : CertTree := (.branch false t108890 [(2,t108891),(5,t108892),(6,t108893)])
theorem t70901_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,7,9,8,4] [] [] t70901 = true := by
  dsimp only [t70901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108890_ok,t108891_ok,t108892_ok,t108893_ok]
  decide +kernel
def t70900 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70900_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,9,7,0,8,4] [] [] t70900 = true := by
  decide +kernel
def t70899 : CertTree := (.dual 12 [(1,p 0x5cb4a0b92730839441c834618830c2)] [])
theorem t70899_ok : checkTreeNode 12 85 10 [2,1,0,6,5,9,0,7,0,8,4] [] [] t70899 = true := by
  decide +kernel
def t70898 : CertTree := (.conflictDup 0 3 9 11)
theorem t70898_ok : checkTreeNode 12 85 10 [2,1,9,6,5,0,0,7,0,8,4] [] [] t70898 = true := by
  decide +kernel
def t70897 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70897_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,0,7,0,8,4] [9] [] t70897 = true := by
  decide +kernel
def t70896 : CertTree := (.branch false t108886 [(2,t108887),(5,t108888),(7,t108889)])
theorem t70896_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,7,0,9,8,4] [] [] t70896 = true := by
  dsimp only [t70896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108886_ok,t108887_ok,t108888_ok,t108889_ok]
  decide +kernel
def t70895 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70895_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,7,9,0,8,4] [] [] t70895 = true := by
  decide +kernel
def t70894 : CertTree := (.dual 12 [(1,p 0x5d72d07128308414420834618830c2)] [])
theorem t70894_ok : checkTreeNode 12 85 10 [2,1,0,6,5,9,7,0,0,8,4] [] [] t70894 = true := by
  decide +kernel
def t70893 : CertTree := (.conflictDup 0 3 9 11)
theorem t70893_ok : checkTreeNode 12 85 10 [2,1,9,6,5,0,7,0,0,8,4] [] [] t70893 = true := by
  decide +kernel
def t70892 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70892_ok : checkTreeNode 12 85 10 [2,1,0,6,5,0,7,0,0,8,4] [9] [] t70892 = true := by
  decide +kernel
def t38121 : CertTree := (.branch false t70952 [(2,t70953),(3,t70954),(6,t70955),(7,t70956)])
theorem t38121_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,0,7,8,4] [] [] t38121 = true := by
  dsimp only [t38121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70952_ok,t70953_ok,t70954_ok,t70955_ok,t70956_ok]
  decide +kernel
def t38120 : CertTree := (.branch false t70947 [(2,t70948),(3,t70949),(6,t70950),(9,t70951)])
theorem t38120_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,8,7,0,4] [] [] t38120 = true := by
  dsimp only [t38120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70947_ok,t70948_ok,t70949_ok,t70950_ok,t70951_ok]
  decide +kernel
def t38119 : CertTree := (.branch false t70942 [(2,t70943),(3,t70944),(7,t70945),(9,t70946)])
theorem t38119_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,8,0,7,0,4] [] [] t38119 = true := by
  dsimp only [t38119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70942_ok,t70943_ok,t70944_ok,t70945_ok,t70946_ok]
  decide +kernel
def t38118 : CertTree := (.branch false t70937 [(2,t70938),(6,t70939),(7,t70940),(9,t70941)])
theorem t38118_ok : checkTreeNode 12 85 9 [2,1,0,8,5,6,0,0,7,0,4] [] [] t38118 = true := by
  dsimp only [t38118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70937_ok,t70938_ok,t70939_ok,t70940_ok,t70941_ok]
  decide +kernel
def t38117 : CertTree := (.conflictDup 0 3 4 6)
theorem t38117_ok : checkTreeNode 12 85 9 [2,1,8,0,5,6,0,0,7,0,4] [] [] t38117 = true := by
  decide +kernel
def t38116 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38116_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,0,7,0,4] [8] [] t38116 = true := by
  decide +kernel
def t38115 : CertTree := (.branch false t70932 [(2,t70933),(3,t70934),(6,t70935),(8,t70936)])
theorem t38115_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,7,0,8,4] [] [] t38115 = true := by
  dsimp only [t38115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70932_ok,t70933_ok,t70934_ok,t70935_ok,t70936_ok]
  decide +kernel
def t38114 : CertTree := (.branch false t70927 [(2,t70928),(3,t70929),(6,t70930),(9,t70931)])
theorem t38114_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,7,8,0,4] [] [] t38114 = true := by
  dsimp only [t38114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70927_ok,t70928_ok,t70929_ok,t70930_ok,t70931_ok]
  decide +kernel
def t38113 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38113_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,8,7,0,0,4] [] [] t38113 = true := by
  decide +kernel
def t38112 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38112_ok : checkTreeNode 12 85 9 [2,1,0,8,5,6,0,7,0,0,4] [] [] t38112 = true := by
  decide +kernel
def t38111 : CertTree := (.conflictDup 0 3 4 6)
theorem t38111_ok : checkTreeNode 12 85 9 [2,1,8,0,5,6,0,7,0,0,4] [] [] t38111 = true := by
  decide +kernel
def t38110 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38110_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,0,7,0,0,4] [8] [] t38110 = true := by
  decide +kernel
def t38109 : CertTree := (.branch false t70922 [(2,t70923),(3,t70924),(7,t70925),(8,t70926)])
theorem t38109_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,7,0,0,8,4] [] [] t38109 = true := by
  dsimp only [t38109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70922_ok,t70923_ok,t70924_ok,t70925_ok,t70926_ok]
  decide +kernel
def t38108 : CertTree := (.branch false t70917 [(2,t70918),(3,t70919),(7,t70920),(9,t70921)])
theorem t38108_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,7,0,8,0,4] [] [] t38108 = true := by
  dsimp only [t38108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70917_ok,t70918_ok,t70919_ok,t70920_ok,t70921_ok]
  decide +kernel
def t38107 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t38107_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,7,8,0,0,4] [] [] t38107 = true := by
  decide +kernel
def t38106 : CertTree := (.conflictDup 3 5 5 7)
theorem t38106_ok : checkTreeNode 12 85 9 [2,1,0,8,5,6,7,0,0,0,4] [] [] t38106 = true := by
  decide +kernel
def t38105 : CertTree := (.conflictDup 0 3 4 6)
theorem t38105_ok : checkTreeNode 12 85 9 [2,1,8,0,5,6,7,0,0,0,4] [] [] t38105 = true := by
  decide +kernel
def t38104 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38104_ok : checkTreeNode 12 85 9 [2,1,0,0,5,6,7,0,0,0,4] [8] [] t38104 = true := by
  decide +kernel
def t38103 : CertTree := (.branch false t70912 [(2,t70913),(5,t70914),(6,t70915),(7,t70916)])
theorem t38103_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,0,7,8,4] [] [] t38103 = true := by
  dsimp only [t38103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70912_ok,t70913_ok,t70914_ok,t70915_ok,t70916_ok]
  decide +kernel
def t38102 : CertTree := (.branch false t70907 [(2,t70908),(5,t70909),(6,t70910),(9,t70911)])
theorem t38102_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,8,7,0,4] [] [] t38102 = true := by
  dsimp only [t38102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70907_ok,t70908_ok,t70909_ok,t70910_ok,t70911_ok]
  decide +kernel
def t38101 : CertTree := (.branch false t70902 [(2,t70903),(5,t70904),(7,t70905),(9,t70906)])
theorem t38101_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,8,0,7,0,4] [] [] t38101 = true := by
  dsimp only [t38101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70902_ok,t70903_ok,t70904_ok,t70905_ok,t70906_ok]
  decide +kernel
def t38100 : CertTree := (.dual 33 [(2,p 0x172d492eb92730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t38100_ok : checkTreeNode 12 85 9 [2,1,0,6,5,8,0,0,7,0,4] [] [] t38100 = true := by
  decide +kernel
def t38099 : CertTree := (.conflictDup 0 3 3 5)
theorem t38099_ok : checkTreeNode 12 85 9 [2,1,8,6,5,0,0,0,7,0,4] [] [] t38099 = true := by
  decide +kernel
def t38098 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t38098_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,0,7,0,4] [8] [] t38098 = true := by
  decide +kernel
def t38097 : CertTree := (.branch false t70897 [(2,t70898),(5,t70899),(6,t70900),(8,t70901)])
theorem t38097_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,7,0,8,4] [] [] t38097 = true := by
  dsimp only [t38097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70897_ok,t70898_ok,t70899_ok,t70900_ok,t70901_ok]
  decide +kernel
def t38096 : CertTree := (.dual 10000 [(741,p 0x172d4916a4154c831439882c518828c2),(370,p 0x172d4916a41344731439882c518828c2),(741,p 0xa528318c)] [])
theorem t38096_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,7,8,0,4] [] [] t38096 = true := by
  decide +kernel
def t38095 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38095_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,8,7,0,0,4] [] [] t38095 = true := by
  decide +kernel
def t38094 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38094_ok : checkTreeNode 12 85 9 [2,1,0,6,5,8,0,7,0,0,4] [] [] t38094 = true := by
  decide +kernel
def t38093 : CertTree := (.conflictDup 0 3 3 5)
theorem t38093_ok : checkTreeNode 12 85 9 [2,1,8,6,5,0,0,7,0,0,4] [] [] t38093 = true := by
  decide +kernel
def t38092 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t38092_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,0,7,0,0,4] [8] [] t38092 = true := by
  decide +kernel
def t38091 : CertTree := (.branch false t70892 [(2,t70893),(5,t70894),(7,t70895),(8,t70896)])
theorem t38091_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,7,0,0,8,4] [] [] t38091 = true := by
  dsimp only [t38091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70892_ok,t70893_ok,t70894_ok,t70895_ok,t70896_ok]
  decide +kernel
def t38090 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t38090_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,7,0,8,0,4] [] [] t38090 = true := by
  decide +kernel
def t38089 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38089_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,7,8,0,0,4] [] [] t38089 = true := by
  decide +kernel
def t38088 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38088_ok : checkTreeNode 12 85 9 [2,1,0,6,5,8,7,0,0,0,4] [] [] t38088 = true := by
  decide +kernel
def t38087 : CertTree := (.conflictDup 0 3 3 5)
theorem t38087_ok : checkTreeNode 12 85 9 [2,1,8,6,5,0,7,0,0,0,4] [] [] t38087 = true := by
  decide +kernel
def t38086 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t38086_ok : checkTreeNode 12 85 9 [2,1,0,6,5,0,7,0,0,0,4] [8] [] t38086 = true := by
  decide +kernel
def t19098 : CertTree := (.conflictDup 4 6 9 11)
theorem t19098_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,0,7,4] [] [] t19098 = true := by
  decide +kernel
def t19097 : CertTree := (.branch false t38116 [(2,t38117),(3,t38118),(6,t38119),(7,t38120),(9,t38121)])
theorem t19097_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,7,0,4] [] [] t19097 = true := by
  dsimp only [t19097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38116_ok,t38117_ok,t38118_ok,t38119_ok,t38120_ok,t38121_ok]
  decide +kernel
def t19096 : CertTree := (.branch false t38110 [(2,t38111),(3,t38112),(6,t38113),(8,t38114),(9,t38115)])
theorem t19096_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,7,0,0,4] [] [] t19096 = true := by
  dsimp only [t19096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38110_ok,t38111_ok,t38112_ok,t38113_ok,t38114_ok,t38115_ok]
  decide +kernel
def t19095 : CertTree := (.branch false t38104 [(2,t38105),(3,t38106),(7,t38107),(8,t38108),(9,t38109)])
theorem t19095_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,7,0,0,0,4] [] [] t19095 = true := by
  dsimp only [t19095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38104_ok,t38105_ok,t38106_ok,t38107_ok,t38108_ok,t38109_ok]
  decide +kernel
def t19094 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19094_ok : checkTreeNode 12 85 8 [2,1,0,7,5,6,0,0,0,0,4] [] [] t19094 = true := by
  decide +kernel
def t19093 : CertTree := (.dual 10004 [(690,p 0x2ebae992730839478c41862083102),(1034,p 0x174d13c73982108),(1035,p 0x2e9a239ce),(689,p 0x2a9a239ce),(1035,p 0xaa64210)] [])
theorem t19093_ok : checkTreeNode 12 85 8 [2,1,7,0,5,6,0,0,0,0,4] [] [] t19093 = true := by
  decide +kernel
def t19092 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19092_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,0,0,4] [7] [] t19092 = true := by
  decide +kernel
def t19091 : CertTree := (.conflictDup 3 5 9 11)
theorem t19091_ok : checkTreeNode 12 85 8 [2,1,0,6,5,0,0,0,0,7,4] [] [] t19091 = true := by
  decide +kernel
def t19090 : CertTree := (.branch false t38098 [(2,t38099),(5,t38100),(6,t38101),(7,t38102),(9,t38103)])
theorem t19090_ok : checkTreeNode 12 85 8 [2,1,0,6,5,0,0,0,7,0,4] [] [] t19090 = true := by
  dsimp only [t19090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38098_ok,t38099_ok,t38100_ok,t38101_ok,t38102_ok,t38103_ok]
  decide +kernel
def t19089 : CertTree := (.branch false t38092 [(2,t38093),(5,t38094),(6,t38095),(8,t38096),(9,t38097)])
theorem t19089_ok : checkTreeNode 12 85 8 [2,1,0,6,5,0,0,7,0,0,4] [] [] t19089 = true := by
  dsimp only [t19089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38092_ok,t38093_ok,t38094_ok,t38095_ok,t38096_ok,t38097_ok]
  decide +kernel
def t19088 : CertTree := (.branch false t38086 [(2,t38087),(5,t38088),(7,t38089),(8,t38090),(9,t38091)])
theorem t19088_ok : checkTreeNode 12 85 8 [2,1,0,6,5,0,7,0,0,0,4] [] [] t19088 = true := by
  dsimp only [t19088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38086_ok,t38087_ok,t38088_ok,t38089_ok,t38090_ok,t38091_ok]
  decide +kernel
def t19087 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19087_ok : checkTreeNode 12 85 8 [2,1,0,6,5,7,0,0,0,0,4] [] [] t19087 = true := by
  decide +kernel
def t19086 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t19086_ok : checkTreeNode 12 85 8 [2,1,7,6,5,0,0,0,0,0,4] [] [] t19086 = true := by
  decide +kernel
def t19085 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t19085_ok : checkTreeNode 12 85 8 [2,1,0,6,5,0,0,0,0,0,4] [7] [] t19085 = true := by
  decide +kernel
def t8855 : CertTree := (.branch false t19092 [(2,t19093),(3,t19094),(6,t19095),(7,t19096),(8,t19097),(9,t19098)])
theorem t8855_ok : checkTreeNode 12 85 7 [2,1,0,0,5,6,0,0,0,0,4] [] [] t8855 = true := by
  dsimp only [t8855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19092_ok,t19093_ok,t19094_ok,t19095_ok,t19096_ok,t19097_ok,t19098_ok]
  decide +kernel
def t8854 : CertTree := (.branch false t19085 [(2,t19086),(5,t19087),(6,t19088),(7,t19089),(8,t19090),(9,t19091)])
theorem t8854_ok : checkTreeNode 12 85 7 [2,1,0,6,5,0,0,0,0,0,4] [] [] t8854 = true := by
  dsimp only [t8854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19085_ok,t19086_ok,t19087_ok,t19088_ok,t19089_ok,t19090_ok,t19091_ok]
  decide +kernel
end Pure12L85
