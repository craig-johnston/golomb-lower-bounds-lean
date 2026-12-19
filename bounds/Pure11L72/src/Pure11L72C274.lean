import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229624 : CertTree := (.conflictDup 3 6 6 10)
theorem t229624_ok : checkTreeNode 11 72 17 [4,13,1,11,9,6,16,3,5,2] [] [] t229624 = true := by
  decide +kernel
def t229623 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229623_ok : checkTreeNode 11 72 17 [4,13,1,11,9,6,0,3,5,2] [16] [] t229623 = true := by
  decide +kernel
def t228059 : CertTree := (.branch false t229623 [(6,t229624)])
theorem t228059_ok : checkTreeNode 11 72 16 [4,13,1,11,9,6,0,3,5,2] [] [] t228059 = true := by
  dsimp only [t228059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229623_ok,t229624_ok]
  decide +kernel
def t228058 : CertTree := (.conflictDup 5 8 8 10)
theorem t228058_ok : checkTreeNode 11 72 16 [4,6,1,0,8,5,9,3,15,2] [] [] t228058 = true := by
  decide +kernel
def t228057 : CertTree := (.conflictDup 1 4 4 7)
theorem t228057_ok : checkTreeNode 11 72 16 [4,6,1,15,8,5,9,3,0,2] [] [] t228057 = true := by
  decide +kernel
def t228056 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t228056_ok : checkTreeNode 11 72 16 [4,6,1,0,8,5,9,3,0,2] [15] [] t228056 = true := by
  decide +kernel
def t224984 : CertTree := (.advance 4 6 t228059)
theorem t224984_ok : checkTreeNode 11 72 15 [4,13,1,11,9,6,0,3,5,2] [] [] t224984 = true := by
  dsimp only [t224984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228059_ok]
  decide +kernel
def t224983 : CertTree := (.conflictDup 1 5 5 10)
theorem t224983_ok : checkTreeNode 11 72 15 [4,14,1,11,6,9,13,3,5,2] [] [] t224983 = true := by
  decide +kernel
def t224982 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t224982_ok : checkTreeNode 11 72 15 [4,0,1,11,6,9,13,3,5,2] [14] [] t224982 = true := by
  decide +kernel
def t224981 : CertTree := (.branch false t228056 [(3,t228057),(8,t228058)])
theorem t224981_ok : checkTreeNode 11 72 15 [4,6,1,0,8,5,9,3,0,2] [] [] t224981 = true := by
  dsimp only [t224981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228056_ok,t228057_ok,t228058_ok]
  decide +kernel
def t224980 : CertTree := (.conflictDup 5 7 7 9)
theorem t224980_ok : checkTreeNode 11 72 15 [4,6,1,0,5,8,9,3,14,2] [] [] t224980 = true := by
  decide +kernel
def t224979 : CertTree := (.conflictDup 2 5 5 8)
theorem t224979_ok : checkTreeNode 11 72 15 [4,6,1,14,5,8,9,3,0,2] [] [] t224979 = true := by
  decide +kernel
def t224978 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224978_ok : checkTreeNode 11 72 15 [4,6,1,0,5,8,9,3,0,2] [14] [] t224978 = true := by
  decide +kernel
def t224977 : CertTree := (.conflictDup 2 4 8 10)
theorem t224977_ok : checkTreeNode 11 72 15 [4,5,1,14,7,12,8,3,13,2] [] [] t224977 = true := by
  decide +kernel
def t224976 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224976_ok : checkTreeNode 11 72 15 [4,5,1,0,7,12,8,3,13,2] [14] [] t224976 = true := by
  decide +kernel
def t218158 : CertTree := (.conflictDup 2 5 6 9)
theorem t218158_ok : checkTreeNode 11 72 14 [4,0,1,11,9,6,13,3,5,2] [] [] t218158 = true := by
  decide +kernel
def t218157 : CertTree := (.advance 1 3 t224984)
theorem t218157_ok : checkTreeNode 11 72 14 [4,13,1,11,9,6,0,3,5,2] [] [] t218157 = true := by
  dsimp only [t218157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224984_ok]
  decide +kernel
def t218156 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t218156_ok : checkTreeNode 11 72 14 [4,0,1,11,9,6,0,3,5,2] [13] [] t218156 = true := by
  decide +kernel
def t218155 : CertTree := (.branch false t224982 [(1,t224983)])
theorem t218155_ok : checkTreeNode 11 72 14 [4,0,1,11,6,9,13,3,5,2] [] [] t218155 = true := by
  dsimp only [t218155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224982_ok,t224983_ok]
  decide +kernel
def t218154 : CertTree := (.conflictDup 0 2 3 5)
theorem t218154_ok : checkTreeNode 11 72 14 [4,13,1,11,6,9,0,3,5,2] [] [] t218154 = true := by
  decide +kernel
def t218153 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t218153_ok : checkTreeNode 11 72 14 [4,0,1,11,6,9,0,3,5,2] [13] [] t218153 = true := by
  decide +kernel
def t218152 : CertTree := (.advance 5 7 t224981)
theorem t218152_ok : checkTreeNode 11 72 14 [4,6,1,0,8,5,9,3,0,2] [] [] t218152 = true := by
  dsimp only [t218152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224981_ok]
  decide +kernel
def t218151 : CertTree := (.branch false t224978 [(3,t224979),(8,t224980)])
theorem t218151_ok : checkTreeNode 11 72 14 [4,6,1,0,5,8,9,3,0,2] [] [] t218151 = true := by
  dsimp only [t218151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224978_ok,t224979_ok,t224980_ok]
  decide +kernel
def t218150 : CertTree := (.branch false t224976 [(3,t224977)])
theorem t218150_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,8,3,13,2] [] [] t218150 = true := by
  dsimp only [t218150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224976_ok,t224977_ok]
  decide +kernel
def t218149 : CertTree := (.conflictDup 0 4 5 8)
theorem t218149_ok : checkTreeNode 11 72 14 [4,5,1,13,7,12,8,3,0,2] [] [] t218149 = true := by
  decide +kernel
def t218148 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218148_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,8,3,0,2] [13] [] t218148 = true := by
  decide +kernel
def t203841 : CertTree := (.branch false t218156 [(1,t218157),(6,t218158)])
theorem t203841_ok : checkTreeNode 11 72 13 [4,0,1,11,9,6,0,3,5,2] [] [] t203841 = true := by
  dsimp only [t203841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218156_ok,t218157_ok,t218158_ok]
  decide +kernel
def t203840 : CertTree := (.branch false t218153 [(1,t218154),(6,t218155)])
theorem t203840_ok : checkTreeNode 11 72 13 [4,0,1,11,6,9,0,3,5,2] [] [] t203840 = true := by
  dsimp only [t203840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218153_ok,t218154_ok,t218155_ok]
  decide +kernel
def t203839 : CertTree := (.advance 4 6 t218152)
theorem t203839_ok : checkTreeNode 11 72 13 [4,6,1,0,8,5,9,3,0,2] [] [] t203839 = true := by
  dsimp only [t203839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218152_ok]
  decide +kernel
def t203838 : CertTree := (.advance 4 6 t218151)
theorem t203838_ok : checkTreeNode 11 72 13 [4,6,1,0,5,8,9,3,0,2] [] [] t203838 = true := by
  dsimp only [t203838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218151_ok]
  decide +kernel
def t203837 : CertTree := (.conflictDup 6 8 8 10)
theorem t203837_ok : checkTreeNode 11 72 13 [4,5,1,0,8,7,11,3,12,2] [] [] t203837 = true := by
  decide +kernel
def t203836 : CertTree := (.conflictDup 2 5 5 8)
theorem t203836_ok : checkTreeNode 11 72 13 [4,5,1,12,8,7,11,3,0,2] [] [] t203836 = true := by
  decide +kernel
def t203835 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203835_ok : checkTreeNode 11 72 13 [4,5,1,0,8,7,11,3,0,2] [12] [] t203835 = true := by
  decide +kernel
def t203834 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t203834_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,8,3,12,2] [] [] t203834 = true := by
  decide +kernel
def t203833 : CertTree := (.branch false t218148 [(3,t218149),(8,t218150)])
theorem t203833_ok : checkTreeNode 11 72 13 [4,5,1,0,7,12,8,3,0,2] [] [] t203833 = true := by
  dsimp only [t203833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218148_ok,t218149_ok,t218150_ok]
  decide +kernel
def t203832 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203832_ok : checkTreeNode 11 72 13 [4,5,1,12,7,0,8,3,0,2] [] [] t203832 = true := by
  decide +kernel
def t203831 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203831_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,8,3,0,2] [12] [] t203831 = true := by
  decide +kernel
def t203830 : CertTree := (.conflictDup 6 8 8 10)
theorem t203830_ok : checkTreeNode 11 72 13 [4,5,1,0,7,8,11,3,12,2] [] [] t203830 = true := by
  decide +kernel
def t203829 : CertTree := (.conflictDup 0 4 5 8)
theorem t203829_ok : checkTreeNode 11 72 13 [4,5,1,12,7,8,11,3,0,2] [] [] t203829 = true := by
  decide +kernel
def t203828 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203828_ok : checkTreeNode 11 72 13 [4,5,1,0,7,8,11,3,0,2] [12] [] t203828 = true := by
  decide +kernel
def t177973 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t177973_ok : checkTreeNode 11 72 12 [4,0,1,0,9,6,11,3,5,2] [] [] t177973 = true := by
  decide +kernel
def t177972 : CertTree := (.advance 2 4 t203841)
theorem t177972_ok : checkTreeNode 11 72 12 [4,0,1,11,9,6,0,3,5,2] [] [] t177972 = true := by
  dsimp only [t177972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203841_ok]
  decide +kernel
def t177971 : CertTree := (.conflictDup 0 2 4 6)
theorem t177971_ok : checkTreeNode 11 72 12 [4,11,1,0,9,6,0,3,5,2] [] [] t177971 = true := by
  decide +kernel
def t177970 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177970_ok : checkTreeNode 11 72 12 [4,0,1,0,9,6,0,3,5,2] [11] [] t177970 = true := by
  decide +kernel
def t177969 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t177969_ok : checkTreeNode 11 72 12 [4,0,1,0,6,9,11,3,5,2] [] [] t177969 = true := by
  decide +kernel
def t177968 : CertTree := (.advance 2 4 t203840)
theorem t177968_ok : checkTreeNode 11 72 12 [4,0,1,11,6,9,0,3,5,2] [] [] t177968 = true := by
  dsimp only [t177968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203840_ok]
  decide +kernel
def t177967 : CertTree := (.conflictDup 0 2 4 6)
theorem t177967_ok : checkTreeNode 11 72 12 [4,11,1,0,6,9,0,3,5,2] [] [] t177967 = true := by
  decide +kernel
def t177966 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177966_ok : checkTreeNode 11 72 12 [4,0,1,0,6,9,0,3,5,2] [11] [] t177966 = true := by
  decide +kernel
def t177965 : CertTree := (.advance 6 8 t203839)
theorem t177965_ok : checkTreeNode 11 72 12 [4,6,1,0,8,5,9,3,0,2] [] [] t177965 = true := by
  dsimp only [t177965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203839_ok]
  decide +kernel
def t177964 : CertTree := (.advance 6 8 t203838)
theorem t177964_ok : checkTreeNode 11 72 12 [4,6,1,0,5,8,9,3,0,2] [] [] t177964 = true := by
  dsimp only [t177964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203838_ok]
  decide +kernel
def t177963 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177963_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,0,3,11,2] [] [] t177963 = true := by
  decide +kernel
def t177962 : CertTree := (.branch false t203835 [(3,t203836),(8,t203837)])
theorem t177962_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,11,3,0,2] [] [] t177962 = true := by
  dsimp only [t177962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203835_ok,t203836_ok,t203837_ok]
  decide +kernel
def t177961 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t177961_ok : checkTreeNode 11 72 12 [4,5,1,11,8,7,0,3,0,2] [] [] t177961 = true := by
  decide +kernel
def t177960 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177960_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,0,3,0,2] [11] [] t177960 = true := by
  decide +kernel
def t177959 : CertTree := (.branch false t203831 [(3,t203832),(5,t203833),(8,t203834)])
theorem t177959_ok : checkTreeNode 11 72 12 [4,5,1,0,7,0,8,3,0,2] [] [] t177959 = true := by
  dsimp only [t177959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203831_ok,t203832_ok,t203833_ok,t203834_ok]
  decide +kernel
def t177958 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177958_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,0,3,11,2] [] [] t177958 = true := by
  decide +kernel
def t177957 : CertTree := (.branch false t203828 [(3,t203829),(8,t203830)])
theorem t177957_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,11,3,0,2] [] [] t177957 = true := by
  dsimp only [t177957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203828_ok,t203829_ok,t203830_ok]
  decide +kernel
def t177956 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t177956_ok : checkTreeNode 11 72 12 [4,5,1,11,7,8,0,3,0,2] [] [] t177956 = true := by
  decide +kernel
def t177955 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177955_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,0,3,0,2] [11] [] t177955 = true := by
  decide +kernel
def t143976 : CertTree := (.branch false t177970 [(1,t177971),(3,t177972),(6,t177973)])
theorem t143976_ok : checkTreeNode 11 72 11 [4,0,1,0,9,6,0,3,5,2] [] [] t143976 = true := by
  dsimp only [t143976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177970_ok,t177971_ok,t177972_ok,t177973_ok]
  decide +kernel
def t143975 : CertTree := (.branch false t177966 [(1,t177967),(3,t177968),(6,t177969)])
theorem t143975_ok : checkTreeNode 11 72 11 [4,0,1,0,6,9,0,3,5,2] [] [] t143975 = true := by
  dsimp only [t143975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177966_ok,t177967_ok,t177968_ok,t177969_ok]
  decide +kernel
def t143974 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143974_ok : checkTreeNode 11 72 11 [4,0,1,0,7,5,10,3,6,2] [] [] t143974 = true := by
  decide +kernel
def t143973 : CertTree := (.conflictDup 2 4 7 10)
theorem t143973_ok : checkTreeNode 11 72 11 [4,0,1,10,7,5,0,3,6,2] [] [] t143973 = true := by
  decide +kernel
def t143972 : CertTree := (.conflictDup 1 3 7 10)
theorem t143972_ok : checkTreeNode 11 72 11 [4,10,1,0,7,5,0,3,6,2] [] [] t143972 = true := by
  decide +kernel
def t143971 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143971_ok : checkTreeNode 11 72 11 [4,0,1,0,7,5,0,3,6,2] [10] [] t143971 = true := by
  decide +kernel
def t143970 : CertTree := (.advance 0 3 t177965)
theorem t143970_ok : checkTreeNode 11 72 11 [4,6,1,0,8,5,9,3,0,2] [] [] t143970 = true := by
  dsimp only [t143970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177965_ok]
  decide +kernel
def t143969 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143969_ok : checkTreeNode 11 72 11 [4,0,1,0,5,7,10,3,6,2] [] [] t143969 = true := by
  decide +kernel
def t143968 : CertTree := (.conflictDup 2 4 7 10)
theorem t143968_ok : checkTreeNode 11 72 11 [4,0,1,10,5,7,0,3,6,2] [] [] t143968 = true := by
  decide +kernel
def t143967 : CertTree := (.conflictDup 1 3 7 10)
theorem t143967_ok : checkTreeNode 11 72 11 [4,10,1,0,5,7,0,3,6,2] [] [] t143967 = true := by
  decide +kernel
def t143966 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143966_ok : checkTreeNode 11 72 11 [4,0,1,0,5,7,0,3,6,2] [10] [] t143966 = true := by
  decide +kernel
def t143965 : CertTree := (.advance 0 3 t177964)
theorem t143965_ok : checkTreeNode 11 72 11 [4,6,1,0,5,8,9,3,0,2] [] [] t143965 = true := by
  dsimp only [t143965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177964_ok]
  decide +kernel
def t143964 : CertTree := (.branch false t177960 [(3,t177961),(6,t177962),(8,t177963)])
theorem t143964_ok : checkTreeNode 11 72 11 [4,5,1,0,8,7,0,3,0,2] [] [] t143964 = true := by
  dsimp only [t143964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177960_ok,t177961_ok,t177962_ok,t177963_ok]
  decide +kernel
def t143963 : CertTree := (.advance 6 8 t177959)
theorem t143963_ok : checkTreeNode 11 72 11 [4,5,1,0,7,0,8,3,0,2] [] [] t143963 = true := by
  dsimp only [t143963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177959_ok]
  decide +kernel
def t143962 : CertTree := (.branch false t177955 [(3,t177956),(6,t177957),(8,t177958)])
theorem t143962_ok : checkTreeNode 11 72 11 [4,5,1,0,7,8,0,3,0,2] [] [] t143962 = true := by
  dsimp only [t143962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177955_ok,t177956_ok,t177957_ok,t177958_ok]
  decide +kernel
def t104600 : CertTree := (.conflictDup 0 2 8 10)
theorem t104600_ok : checkTreeNode 11 72 10 [7,4,1,0,6,8,0,3,9,2] [] [] t104600 = true := by
  decide +kernel
def t104599 : CertTree := (.conflictDup 0 3 6 8)
theorem t104599_ok : checkTreeNode 11 72 10 [7,4,1,0,6,8,9,3,0,2] [] [] t104599 = true := by
  decide +kernel
def t104598 : CertTree := (.conflictDup 1 4 4 6)
theorem t104598_ok : checkTreeNode 11 72 10 [7,4,1,9,6,8,0,3,0,2] [] [] t104598 = true := by
  decide +kernel
def t104597 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104597_ok : checkTreeNode 11 72 10 [7,4,1,0,6,8,0,3,0,2] [9] [] t104597 = true := by
  decide +kernel
def t104596 : CertTree := (.conflictDup 0 3 8 10)
theorem t104596_ok : checkTreeNode 11 72 10 [6,4,1,0,8,7,0,3,9,2] [] [] t104596 = true := by
  decide +kernel
def t104595 : CertTree := (.dual 16 [(2,p 0xa94940a49c58a41852082102),(1,p 0x152928122106)] [])
theorem t104595_ok : checkTreeNode 11 72 10 [6,4,1,0,8,7,9,3,0,2] [] [] t104595 = true := by
  decide +kernel
def t104594 : CertTree := (.conflictDup 0 2 2 4)
theorem t104594_ok : checkTreeNode 11 72 10 [6,4,1,9,8,7,0,3,0,2] [] [] t104594 = true := by
  decide +kernel
def t104593 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104593_ok : checkTreeNode 11 72 10 [6,4,1,0,8,7,0,3,0,2] [9] [] t104593 = true := by
  decide +kernel
def t104592 : CertTree := (.conflictDup 0 3 8 10)
theorem t104592_ok : checkTreeNode 11 72 10 [6,4,1,0,7,8,0,3,9,2] [] [] t104592 = true := by
  decide +kernel
def t104591 : CertTree := (.dual 16 [(2,p 0xa94940a49c58a41852082102),(1,p 0x152928122106)] [])
theorem t104591_ok : checkTreeNode 11 72 10 [6,4,1,0,7,8,9,3,0,2] [] [] t104591 = true := by
  decide +kernel
def t104590 : CertTree := (.conflictDup 0 2 2 4)
theorem t104590_ok : checkTreeNode 11 72 10 [6,4,1,9,7,8,0,3,0,2] [] [] t104590 = true := by
  decide +kernel
def t104589 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104589_ok : checkTreeNode 11 72 10 [6,4,1,0,7,8,0,3,0,2] [9] [] t104589 = true := by
  decide +kernel
def t104588 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t104588_ok : checkTreeNode 11 72 10 [4,0,1,0,0,6,9,3,5,2] [] [] t104588 = true := by
  decide +kernel
def t104587 : CertTree := (.advance 7 10 t143976)
theorem t104587_ok : checkTreeNode 11 72 10 [4,0,1,0,9,6,0,3,5,2] [] [] t104587 = true := by
  dsimp only [t104587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143976_ok]
  decide +kernel
def t104586 : CertTree := (.conflictDup 2 4 7 10)
theorem t104586_ok : checkTreeNode 11 72 10 [4,0,1,9,0,6,0,3,5,2] [] [] t104586 = true := by
  decide +kernel
def t104585 : CertTree := (.conflictDup 1 3 7 10)
theorem t104585_ok : checkTreeNode 11 72 10 [4,9,1,0,0,6,0,3,5,2] [] [] t104585 = true := by
  decide +kernel
def t104584 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t104584_ok : checkTreeNode 11 72 10 [4,0,1,0,0,6,0,3,5,2] [9] [] t104584 = true := by
  decide +kernel
def t104583 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t104583_ok : checkTreeNode 11 72 10 [4,0,1,0,6,0,9,3,5,2] [] [] t104583 = true := by
  decide +kernel
def t104582 : CertTree := (.advance 7 10 t143975)
theorem t104582_ok : checkTreeNode 11 72 10 [4,0,1,0,6,9,0,3,5,2] [] [] t104582 = true := by
  dsimp only [t104582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143975_ok]
  decide +kernel
def t104581 : CertTree := (.conflictDup 2 4 7 10)
theorem t104581_ok : checkTreeNode 11 72 10 [4,0,1,9,6,0,0,3,5,2] [] [] t104581 = true := by
  decide +kernel
def t104580 : CertTree := (.conflictDup 1 3 7 10)
theorem t104580_ok : checkTreeNode 11 72 10 [4,9,1,0,6,0,0,3,5,2] [] [] t104580 = true := by
  decide +kernel
def t104579 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t104579_ok : checkTreeNode 11 72 10 [4,0,1,0,6,0,0,3,5,2] [9] [] t104579 = true := by
  decide +kernel
def t104578 : CertTree := (.branch false t143971 [(1,t143972),(3,t143973),(6,t143974)])
theorem t104578_ok : checkTreeNode 11 72 10 [4,0,1,0,7,5,0,3,6,2] [] [] t104578 = true := by
  dsimp only [t104578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143971_ok,t143972_ok,t143973_ok,t143974_ok]
  decide +kernel
def t104577 : CertTree := (.conflictDup 0 3 8 10)
theorem t104577_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,0,3,9,2] [] [] t104577 = true := by
  decide +kernel
def t104576 : CertTree := (.advance 0 2 t143970)
theorem t104576_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,9,3,0,2] [] [] t104576 = true := by
  dsimp only [t104576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143970_ok]
  decide +kernel
def t104575 : CertTree := (.conflictDup 0 2 2 4)
theorem t104575_ok : checkTreeNode 11 72 10 [4,6,1,9,8,5,0,3,0,2] [] [] t104575 = true := by
  decide +kernel
def t104574 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104574_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,0,3,0,2] [9] [] t104574 = true := by
  decide +kernel
def t104573 : CertTree := (.branch false t143966 [(1,t143967),(3,t143968),(6,t143969)])
theorem t104573_ok : checkTreeNode 11 72 10 [4,0,1,0,5,7,0,3,6,2] [] [] t104573 = true := by
  dsimp only [t104573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143966_ok,t143967_ok,t143968_ok,t143969_ok]
  decide +kernel
def t104572 : CertTree := (.conflictDup 0 3 8 10)
theorem t104572_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,0,3,9,2] [] [] t104572 = true := by
  decide +kernel
def t104571 : CertTree := (.advance 0 2 t143965)
theorem t104571_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,9,3,0,2] [] [] t104571 = true := by
  dsimp only [t104571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143965_ok]
  decide +kernel
def t104570 : CertTree := (.conflictDup 0 2 2 4)
theorem t104570_ok : checkTreeNode 11 72 10 [4,6,1,9,5,8,0,3,0,2] [] [] t104570 = true := by
  decide +kernel
def t104569 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104569_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,0,3,0,2] [9] [] t104569 = true := by
  decide +kernel
def t104568 : CertTree := (.advance 0 3 t143964)
theorem t104568_ok : checkTreeNode 11 72 10 [4,5,1,0,8,7,0,3,0,2] [] [] t104568 = true := by
  dsimp only [t104568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143964_ok]
  decide +kernel
def t104567 : CertTree := (.advance 0 3 t143963)
theorem t104567_ok : checkTreeNode 11 72 10 [4,5,1,0,7,0,8,3,0,2] [] [] t104567 = true := by
  dsimp only [t104567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143963_ok]
  decide +kernel
def t104566 : CertTree := (.advance 0 3 t143962)
theorem t104566_ok : checkTreeNode 11 72 10 [4,5,1,0,7,8,0,3,0,2] [] [] t104566 = true := by
  dsimp only [t104566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143962_ok]
  decide +kernel
def t65727 : CertTree := (.conflictDup 0 2 7 9)
theorem t65727_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,0,3,8,2] [] [] t65727 = true := by
  decide +kernel
def t65726 : CertTree := (.conflictDup 0 2 6 8)
theorem t65726_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,8,3,0,2] [] [] t65726 = true := by
  decide +kernel
def t65725 : CertTree := (.branch false t104597 [(3,t104598),(6,t104599),(8,t104600)])
theorem t65725_ok : checkTreeNode 11 72 9 [7,4,1,0,6,8,0,3,0,2] [] [] t65725 = true := by
  dsimp only [t65725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104597_ok,t104598_ok,t104599_ok,t104600_ok]
  decide +kernel
def t65724 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t65724_ok : checkTreeNode 11 72 9 [7,4,1,8,6,0,0,3,0,2] [] [] t65724 = true := by
  decide +kernel
def t65723 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65723_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,0,3,0,2] [8] [] t65723 = true := by
  decide +kernel
def t65722 : CertTree := (.conflictDup 0 2 8 10)
theorem t65722_ok : checkTreeNode 11 72 9 [6,4,1,0,0,7,0,3,8,2] [] [] t65722 = true := by
  decide +kernel
def t65721 : CertTree := (.conflictDup 0 3 6 8)
theorem t65721_ok : checkTreeNode 11 72 9 [6,4,1,0,0,7,8,3,0,2] [] [] t65721 = true := by
  decide +kernel
def t65720 : CertTree := (.branch false t104593 [(3,t104594),(6,t104595),(8,t104596)])
theorem t65720_ok : checkTreeNode 11 72 9 [6,4,1,0,8,7,0,3,0,2] [] [] t65720 = true := by
  dsimp only [t65720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104593_ok,t104594_ok,t104595_ok,t104596_ok]
  decide +kernel
def t65719 : CertTree := (.dual 8 [(1,p 0xa94941120e61a2948),(1,p 0x2a5250448398314a)] [])
theorem t65719_ok : checkTreeNode 11 72 9 [6,4,1,8,0,7,0,3,0,2] [] [] t65719 = true := by
  decide +kernel
def t65718 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65718_ok : checkTreeNode 11 72 9 [6,4,1,0,0,7,0,3,0,2] [8] [] t65718 = true := by
  decide +kernel
def t65717 : CertTree := (.conflictDup 0 2 8 10)
theorem t65717_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,0,3,8,2] [] [] t65717 = true := by
  decide +kernel
def t65716 : CertTree := (.conflictDup 0 3 6 8)
theorem t65716_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,8,3,0,2] [] [] t65716 = true := by
  decide +kernel
def t65715 : CertTree := (.branch false t104589 [(3,t104590),(6,t104591),(8,t104592)])
theorem t65715_ok : checkTreeNode 11 72 9 [6,4,1,0,7,8,0,3,0,2] [] [] t65715 = true := by
  dsimp only [t65715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104589_ok,t104590_ok,t104591_ok,t104592_ok]
  decide +kernel
def t65714 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t65714_ok : checkTreeNode 11 72 9 [6,4,1,8,7,0,0,3,0,2] [] [] t65714 = true := by
  decide +kernel
def t65713 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65713_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,0,3,0,2] [8] [] t65713 = true := by
  decide +kernel
def t65712 : CertTree := (.branch false t104584 [(1,t104585),(3,t104586),(4,t104587),(6,t104588)])
theorem t65712_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,0,3,5,2] [] [] t65712 = true := by
  dsimp only [t65712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104584_ok,t104585_ok,t104586_ok,t104587_ok,t104588_ok]
  decide +kernel
def t65711 : CertTree := (.branch false t104579 [(1,t104580),(3,t104581),(5,t104582),(6,t104583)])
theorem t65711_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,0,3,5,2] [] [] t65711 = true := by
  dsimp only [t65711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104579_ok,t104580_ok,t104581_ok,t104582_ok,t104583_ok]
  decide +kernel
def t65710 : CertTree := (.advance 7 9 t104578)
theorem t65710_ok : checkTreeNode 11 72 9 [4,0,1,0,7,5,0,3,6,2] [] [] t65710 = true := by
  dsimp only [t65710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104578_ok]
  decide +kernel
def t65709 : CertTree := (.conflictDup 4 6 6 8)
theorem t65709_ok : checkTreeNode 11 72 9 [4,0,1,0,6,5,8,3,7,2] [] [] t65709 = true := by
  decide +kernel
def t65708 : CertTree := (.conflictDup 2 4 8 10)
theorem t65708_ok : checkTreeNode 11 72 9 [4,0,1,8,6,5,0,3,7,2] [] [] t65708 = true := by
  decide +kernel
def t65707 : CertTree := (.conflictDup 1 3 8 10)
theorem t65707_ok : checkTreeNode 11 72 9 [4,8,1,0,6,5,0,3,7,2] [] [] t65707 = true := by
  decide +kernel
def t65706 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65706_ok : checkTreeNode 11 72 9 [4,0,1,0,6,5,0,3,7,2] [8] [] t65706 = true := by
  decide +kernel
def t65705 : CertTree := (.conflictDup 0 2 8 10)
theorem t65705_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,0,3,8,2] [] [] t65705 = true := by
  decide +kernel
def t65704 : CertTree := (.conflictDup 0 3 6 8)
theorem t65704_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,8,3,0,2] [] [] t65704 = true := by
  decide +kernel
def t65703 : CertTree := (.branch false t104574 [(3,t104575),(6,t104576),(8,t104577)])
theorem t65703_ok : checkTreeNode 11 72 9 [4,6,1,0,8,5,0,3,0,2] [] [] t65703 = true := by
  dsimp only [t65703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104574_ok,t104575_ok,t104576_ok,t104577_ok]
  decide +kernel
def t65702 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65702_ok : checkTreeNode 11 72 9 [4,6,1,8,0,5,0,3,0,2] [] [] t65702 = true := by
  decide +kernel
def t65701 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65701_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,0,3,0,2] [8] [] t65701 = true := by
  decide +kernel
def t65700 : CertTree := (.advance 7 9 t104573)
theorem t65700_ok : checkTreeNode 11 72 9 [4,0,1,0,5,7,0,3,6,2] [] [] t65700 = true := by
  dsimp only [t65700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104573_ok]
  decide +kernel
def t65699 : CertTree := (.conflictDup 4 6 6 8)
theorem t65699_ok : checkTreeNode 11 72 9 [4,0,1,0,5,6,8,3,7,2] [] [] t65699 = true := by
  decide +kernel
def t65698 : CertTree := (.conflictDup 2 4 8 10)
theorem t65698_ok : checkTreeNode 11 72 9 [4,0,1,8,5,6,0,3,7,2] [] [] t65698 = true := by
  decide +kernel
def t65697 : CertTree := (.conflictDup 1 3 8 10)
theorem t65697_ok : checkTreeNode 11 72 9 [4,8,1,0,5,6,0,3,7,2] [] [] t65697 = true := by
  decide +kernel
def t65696 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65696_ok : checkTreeNode 11 72 9 [4,0,1,0,5,6,0,3,7,2] [8] [] t65696 = true := by
  decide +kernel
def t65695 : CertTree := (.conflictDup 0 2 8 10)
theorem t65695_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,0,3,8,2] [] [] t65695 = true := by
  decide +kernel
def t65694 : CertTree := (.conflictDup 0 3 6 8)
theorem t65694_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,8,3,0,2] [] [] t65694 = true := by
  decide +kernel
def t65693 : CertTree := (.branch false t104569 [(3,t104570),(6,t104571),(8,t104572)])
theorem t65693_ok : checkTreeNode 11 72 9 [4,6,1,0,5,8,0,3,0,2] [] [] t65693 = true := by
  dsimp only [t65693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104569_ok,t104570_ok,t104571_ok,t104572_ok]
  decide +kernel
def t65692 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t65692_ok : checkTreeNode 11 72 9 [4,6,1,8,5,0,0,3,0,2] [] [] t65692 = true := by
  decide +kernel
def t65691 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65691_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,0,3,0,2] [8] [] t65691 = true := by
  decide +kernel
def t65690 : CertTree := (.conflictDup 0 3 8 10)
theorem t65690_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,0,3,8,2] [] [] t65690 = true := by
  decide +kernel
def t65689 : CertTree := (.dual 8 [(1,p 0x1529281a58a41842082102),(1,p 0x54a4a06922106),(2,p 0x294a)] [])
theorem t65689_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,8,3,0,2] [] [] t65689 = true := by
  decide +kernel
def t65688 : CertTree := (.advance 0 2 t104568)
theorem t65688_ok : checkTreeNode 11 72 9 [4,5,1,0,8,7,0,3,0,2] [] [] t65688 = true := by
  dsimp only [t65688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104568_ok]
  decide +kernel
def t65687 : CertTree := (.conflictDup 0 2 2 4)
theorem t65687_ok : checkTreeNode 11 72 9 [4,5,1,8,0,7,0,3,0,2] [] [] t65687 = true := by
  decide +kernel
def t65686 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65686_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,0,3,0,2] [8] [] t65686 = true := by
  decide +kernel
def t65685 : CertTree := (.conflictDup 0 3 8 10)
theorem t65685_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,0,3,8,2] [] [] t65685 = true := by
  decide +kernel
def t65684 : CertTree := (.advance 0 2 t104567)
theorem t65684_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,8,3,0,2] [] [] t65684 = true := by
  dsimp only [t65684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104567_ok]
  decide +kernel
def t65683 : CertTree := (.advance 0 2 t104566)
theorem t65683_ok : checkTreeNode 11 72 9 [4,5,1,0,7,8,0,3,0,2] [] [] t65683 = true := by
  dsimp only [t65683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104566_ok]
  decide +kernel
def t65682 : CertTree := (.conflictDup 0 2 2 4)
theorem t65682_ok : checkTreeNode 11 72 9 [4,5,1,8,7,0,0,3,0,2] [] [] t65682 = true := by
  decide +kernel
def t65681 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65681_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,0,3,0,2] [8] [] t65681 = true := by
  decide +kernel
def t34725 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34725_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,0,3,7,2] [] [] t34725 = true := by
  decide +kernel
def t34724 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t34724_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,7,3,0,2] [] [] t34724 = true := by
  decide +kernel
def t34723 : CertTree := (.dual 10000 [(714,p 0xa94941520e610728d18830a4109),(238,p 0x54a4a088e730b1483084107),(1191,p 0x2a52504473984884187)] [])
theorem t34723_ok : checkTreeNode 11 72 8 [0,4,1,0,6,7,0,3,0,2] [] [] t34723 = true := by
  decide +kernel
def t34722 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34722_ok : checkTreeNode 11 72 8 [0,4,1,7,6,0,0,3,0,2] [] [] t34722 = true := by
  decide +kernel
def t34721 : CertTree := (.branch false t65723 [(3,t65724),(5,t65725),(6,t65726),(8,t65727)])
theorem t34721_ok : checkTreeNode 11 72 8 [7,4,1,0,6,0,0,3,0,2] [] [] t34721 = true := by
  dsimp only [t34721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65723_ok,t65724_ok,t65725_ok,t65726_ok,t65727_ok]
  decide +kernel
def t34720 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34720_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,0,3,0,2] [7] [] t34720 = true := by
  decide +kernel
def t34719 : CertTree := (.conflictDup 0 2 7 9)
theorem t34719_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,0,3,7,2] [] [] t34719 = true := by
  decide +kernel
def t34718 : CertTree := (.conflictDup 0 2 6 8)
theorem t34718_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,7,3,0,2] [] [] t34718 = true := by
  decide +kernel
def t34717 : CertTree := (.branch false t65718 [(3,t65719),(4,t65720),(6,t65721),(8,t65722)])
theorem t34717_ok : checkTreeNode 11 72 8 [6,4,1,0,0,7,0,3,0,2] [] [] t34717 = true := by
  dsimp only [t34717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65718_ok,t65719_ok,t65720_ok,t65721_ok,t65722_ok]
  decide +kernel
def t34716 : CertTree := (.branch false t65713 [(3,t65714),(5,t65715),(6,t65716),(8,t65717)])
theorem t34716_ok : checkTreeNode 11 72 8 [6,4,1,0,7,0,0,3,0,2] [] [] t34716 = true := by
  dsimp only [t34716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65713_ok,t65714_ok,t65715_ok,t65716_ok,t65717_ok]
  decide +kernel
def t34715 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t34715_ok : checkTreeNode 11 72 8 [6,4,1,7,0,0,0,3,0,2] [] [] t34715 = true := by
  decide +kernel
def t34714 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t34714_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,0,3,0,2] [7] [] t34714 = true := by
  decide +kernel
def t34713 : CertTree := (.advance 7 9 t65712)
theorem t34713_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,3,5,2] [] [] t34713 = true := by
  dsimp only [t34713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65712_ok]
  decide +kernel
def t34712 : CertTree := (.advance 7 9 t65711)
theorem t34712_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,3,5,2] [] [] t34712 = true := by
  dsimp only [t34712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65711_ok]
  decide +kernel
def t34711 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t34711_ok : checkTreeNode 11 72 8 [4,0,1,0,0,5,7,3,6,2] [] [] t34711 = true := by
  decide +kernel
def t34710 : CertTree := (.advance 8 10 t65710)
theorem t34710_ok : checkTreeNode 11 72 8 [4,0,1,0,7,5,0,3,6,2] [] [] t34710 = true := by
  dsimp only [t34710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65710_ok]
  decide +kernel
def t34709 : CertTree := (.conflictDup 2 4 8 10)
theorem t34709_ok : checkTreeNode 11 72 8 [4,0,1,7,0,5,0,3,6,2] [] [] t34709 = true := by
  decide +kernel
def t34708 : CertTree := (.conflictDup 1 3 8 10)
theorem t34708_ok : checkTreeNode 11 72 8 [4,7,1,0,0,5,0,3,6,2] [] [] t34708 = true := by
  decide +kernel
def t34707 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34707_ok : checkTreeNode 11 72 8 [4,0,1,0,0,5,0,3,6,2] [7] [] t34707 = true := by
  decide +kernel
def t34706 : CertTree := (.branch false t65706 [(1,t65707),(3,t65708),(6,t65709)])
theorem t34706_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,0,3,7,2] [] [] t34706 = true := by
  dsimp only [t34706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65706_ok,t65707_ok,t65708_ok,t65709_ok]
  decide +kernel
def t34705 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34705_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,7,3,0,2] [] [] t34705 = true := by
  decide +kernel
def t34704 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34704_ok : checkTreeNode 11 72 8 [4,0,1,7,6,5,0,3,0,2] [] [] t34704 = true := by
  decide +kernel
def t34703 : CertTree := (.conflictDup 0 2 4 6)
theorem t34703_ok : checkTreeNode 11 72 8 [4,7,1,0,6,5,0,3,0,2] [] [] t34703 = true := by
  decide +kernel
def t34702 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34702_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,0,3,0,2] [7] [] t34702 = true := by
  decide +kernel
def t34701 : CertTree := (.branch false t65701 [(3,t65702),(4,t65703),(6,t65704),(8,t65705)])
theorem t34701_ok : checkTreeNode 11 72 8 [4,6,1,0,0,5,0,3,0,2] [] [] t34701 = true := by
  dsimp only [t34701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65701_ok,t65702_ok,t65703_ok,t65704_ok,t65705_ok]
  decide +kernel
def t34700 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34700_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,7,3,6,2] [] [] t34700 = true := by
  decide +kernel
def t34699 : CertTree := (.advance 8 10 t65700)
theorem t34699_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,0,3,6,2] [] [] t34699 = true := by
  dsimp only [t34699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65700_ok]
  decide +kernel
def t34698 : CertTree := (.conflictDup 2 4 8 10)
theorem t34698_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,0,3,6,2] [] [] t34698 = true := by
  decide +kernel
def t34697 : CertTree := (.conflictDup 1 3 8 10)
theorem t34697_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,0,3,6,2] [] [] t34697 = true := by
  decide +kernel
def t34696 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34696_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,0,3,6,2] [7] [] t34696 = true := by
  decide +kernel
def t34695 : CertTree := (.branch false t65696 [(1,t65697),(3,t65698),(6,t65699)])
theorem t34695_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,0,3,7,2] [] [] t34695 = true := by
  dsimp only [t34695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65696_ok,t65697_ok,t65698_ok,t65699_ok]
  decide +kernel
def t34694 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34694_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,7,3,0,2] [] [] t34694 = true := by
  decide +kernel
def t34693 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34693_ok : checkTreeNode 11 72 8 [4,0,1,7,5,6,0,3,0,2] [] [] t34693 = true := by
  decide +kernel
def t34692 : CertTree := (.conflictDup 0 2 4 6)
theorem t34692_ok : checkTreeNode 11 72 8 [4,7,1,0,5,6,0,3,0,2] [] [] t34692 = true := by
  decide +kernel
def t34691 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34691_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,0,3,0,2] [7] [] t34691 = true := by
  decide +kernel
def t34690 : CertTree := (.branch false t65691 [(3,t65692),(5,t65693),(6,t65694),(8,t65695)])
theorem t34690_ok : checkTreeNode 11 72 8 [4,6,1,0,5,0,0,3,0,2] [] [] t34690 = true := by
  dsimp only [t34690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65691_ok,t65692_ok,t65693_ok,t65694_ok,t65695_ok]
  decide +kernel
def t34689 : CertTree := (.conflictDup 0 2 8 10)
theorem t34689_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,0,3,7,2] [] [] t34689 = true := by
  decide +kernel
def t34688 : CertTree := (.conflictDup 0 3 6 8)
theorem t34688_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,7,3,0,2] [] [] t34688 = true := by
  decide +kernel
def t34687 : CertTree := (.branch false t65686 [(3,t65687),(4,t65688),(6,t65689),(8,t65690)])
theorem t34687_ok : checkTreeNode 11 72 8 [4,5,1,0,0,7,0,3,0,2] [] [] t34687 = true := by
  dsimp only [t34687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65686_ok,t65687_ok,t65688_ok,t65689_ok,t65690_ok]
  decide +kernel
def t34686 : CertTree := (.branch false t65681 [(3,t65682),(5,t65683),(6,t65684),(8,t65685)])
theorem t34686_ok : checkTreeNode 11 72 8 [4,5,1,0,7,0,0,3,0,2] [] [] t34686 = true := by
  dsimp only [t34686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65681_ok,t65682_ok,t65683_ok,t65684_ok,t65685_ok]
  decide +kernel
def t34685 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t34685_ok : checkTreeNode 11 72 8 [4,5,1,7,0,0,0,3,0,2] [] [] t34685 = true := by
  decide +kernel
def t34684 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t34684_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,0,3,0,2] [7] [] t34684 = true := by
  decide +kernel
def t15460 : CertTree := (.dual 10002 [(417,p 0x55334d1883084109),(625,p 0x2a89a58a4187),(833,p 0x2669a58a4187),(417,p 0x2269a4884187),(833,p 0x68a5283),(1250,p 0xc6303)] [])
theorem t15460_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,0,3,6,2] [] [] t15460 = true := by
  decide +kernel
def t15459 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t15459_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,6,3,0,2] [] [] t15459 = true := by
  decide +kernel
def t15458 : CertTree := (.dual 10004 [(385,p 0x1529282a41cc44d18830c410b),(1153,p 0x1529282241cc3491083084107),(770,p 0x1529282239cc3491083084107),(1923,p 0xa5283)] [])
theorem t15458_ok : checkTreeNode 11 72 7 [0,4,1,0,0,6,0,3,0,2] [] [] t15458 = true := by
  decide +kernel
def t15457 : CertTree := (.branch false t34720 [(0,t34721),(3,t34722),(5,t34723),(6,t34724),(8,t34725)])
theorem t15457_ok : checkTreeNode 11 72 7 [0,4,1,0,6,0,0,3,0,2] [] [] t15457 = true := by
  dsimp only [t15457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34720_ok,t34721_ok,t34722_ok,t34723_ok,t34724_ok,t34725_ok]
  decide +kernel
def t15456 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t15456_ok : checkTreeNode 11 72 7 [0,4,1,6,0,0,0,3,0,2] [] [] t15456 = true := by
  decide +kernel
def t15455 : CertTree := (.branch false t34714 [(3,t34715),(4,t34716),(5,t34717),(6,t34718),(8,t34719)])
theorem t15455_ok : checkTreeNode 11 72 7 [6,4,1,0,0,0,0,3,0,2] [] [] t15455 = true := by
  dsimp only [t15455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34714_ok,t34715_ok,t34716_ok,t34717_ok,t34718_ok,t34719_ok]
  decide +kernel
def t15454 : CertTree := (.dual 30 [(1,p 0x2a525055544f18830a410b),(2,p 0x2a52505513cd1483084109),(2,p 0x54a4a079e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t15454_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,0,3,0,2] [6] [] t15454 = true := by
  decide +kernel
def t15453 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15453_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,6,3,5,2] [] [] t15453 = true := by
  decide +kernel
def t15452 : CertTree := (.advance 8 10 t34713)
theorem t15452_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,0,3,5,2] [] [] t15452 = true := by
  dsimp only [t15452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34713_ok]
  decide +kernel
def t15451 : CertTree := (.advance 8 10 t34712)
theorem t15451_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,0,3,5,2] [] [] t15451 = true := by
  dsimp only [t15451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34712_ok]
  decide +kernel
def t15450 : CertTree := (.conflictDup 2 4 8 10)
theorem t15450_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,0,3,5,2] [] [] t15450 = true := by
  decide +kernel
def t15449 : CertTree := (.conflictDup 1 3 8 10)
theorem t15449_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,0,3,5,2] [] [] t15449 = true := by
  decide +kernel
def t15448 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15448_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,3,5,2] [6] [] t15448 = true := by
  decide +kernel
def t15447 : CertTree := (.branch false t34707 [(1,t34708),(3,t34709),(4,t34710),(6,t34711)])
theorem t15447_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,0,3,6,2] [] [] t15447 = true := by
  dsimp only [t15447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34707_ok,t34708_ok,t34709_ok,t34710_ok,t34711_ok]
  decide +kernel
def t15446 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15446_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,6,3,0,2] [] [] t15446 = true := by
  decide +kernel
def t15445 : CertTree := (.branch false t34702 [(1,t34703),(3,t34704),(6,t34705),(8,t34706)])
theorem t15445_ok : checkTreeNode 11 72 7 [4,0,1,0,6,5,0,3,0,2] [] [] t15445 = true := by
  dsimp only [t15445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34702_ok,t34703_ok,t34704_ok,t34705_ok,t34706_ok]
  decide +kernel
def t15444 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15444_ok : checkTreeNode 11 72 7 [4,0,1,6,0,5,0,3,0,2] [] [] t15444 = true := by
  decide +kernel
def t15443 : CertTree := (.advance 1 3 t34701)
theorem t15443_ok : checkTreeNode 11 72 7 [4,6,1,0,0,5,0,3,0,2] [] [] t15443 = true := by
  dsimp only [t15443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34701_ok]
  decide +kernel
def t15442 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15442_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,0,3,0,2] [6] [] t15442 = true := by
  decide +kernel
def t15441 : CertTree := (.branch false t34696 [(1,t34697),(3,t34698),(5,t34699),(6,t34700)])
theorem t15441_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,0,3,6,2] [] [] t15441 = true := by
  dsimp only [t15441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34696_ok,t34697_ok,t34698_ok,t34699_ok,t34700_ok]
  decide +kernel
def t15440 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15440_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,6,3,0,2] [] [] t15440 = true := by
  decide +kernel
def t15439 : CertTree := (.branch false t34691 [(1,t34692),(3,t34693),(6,t34694),(8,t34695)])
theorem t15439_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,0,3,0,2] [] [] t15439 = true := by
  dsimp only [t15439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34691_ok,t34692_ok,t34693_ok,t34694_ok,t34695_ok]
  decide +kernel
def t15438 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15438_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,0,3,0,2] [] [] t15438 = true := by
  decide +kernel
def t15437 : CertTree := (.advance 1 3 t34690)
theorem t15437_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,0,3,0,2] [] [] t15437 = true := by
  dsimp only [t15437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34690_ok]
  decide +kernel
def t15436 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15436_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,0,3,0,2] [6] [] t15436 = true := by
  decide +kernel
def t15435 : CertTree := (.branch false t34684 [(3,t34685),(4,t34686),(5,t34687),(6,t34688),(8,t34689)])
theorem t15435_ok : checkTreeNode 11 72 7 [4,5,1,0,0,0,0,3,0,2] [] [] t15435 = true := by
  dsimp only [t15435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34684_ok,t34685_ok,t34686_ok,t34687_ok,t34688_ok,t34689_ok]
  decide +kernel
def t5288 : CertTree := (.branch false t15454 [(0,t15455),(3,t15456),(4,t15457),(5,t15458),(6,t15459),(8,t15460)])
theorem t5288_ok : checkTreeNode 11 72 6 [0,4,1,0,0,0,0,3,0,2] [] [] t5288 = true := by
  dsimp only [t5288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15454_ok,t15455_ok,t15456_ok,t15457_ok,t15458_ok,t15459_ok,t15460_ok]
  decide +kernel
def t5287 : CertTree := (.branch false t15448 [(1,t15449),(3,t15450),(4,t15451),(5,t15452),(6,t15453)])
theorem t5287_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,0,3,5,2] [] [] t5287 = true := by
  dsimp only [t5287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15448_ok,t15449_ok,t15450_ok,t15451_ok,t15452_ok,t15453_ok]
  decide +kernel
def t5286 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t5286_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,5,3,0,2] [] [] t5286 = true := by
  decide +kernel
def t5285 : CertTree := (.branch false t15442 [(1,t15443),(3,t15444),(4,t15445),(6,t15446),(8,t15447)])
theorem t5285_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,0,3,0,2] [] [] t5285 = true := by
  dsimp only [t5285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15442_ok,t15443_ok,t15444_ok,t15445_ok,t15446_ok,t15447_ok]
  decide +kernel
def t5284 : CertTree := (.branch false t15436 [(1,t15437),(3,t15438),(5,t15439),(6,t15440),(8,t15441)])
theorem t5284_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,0,3,0,2] [] [] t5284 = true := by
  dsimp only [t5284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15436_ok,t15437_ok,t15438_ok,t15439_ok,t15440_ok,t15441_ok]
  decide +kernel
def t5283 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5283_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,0,3,0,2] [] [] t5283 = true := by
  decide +kernel
def t5282 : CertTree := (.advance 1 3 t15435)
theorem t5282_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,0,3,0,2] [] [] t5282 = true := by
  dsimp only [t5282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15435_ok]
  decide +kernel
def t5281 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t5281_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,0,3,0,2] [5] [] t5281 = true := by
  decide +kernel
def t1396 : CertTree := (.dual 9999 [(833,p 0x2a52505533c629031462c9),(417,p 0x2a52504d13462903146249),(208,p 0x2a525044f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1396_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,0,3,0,2] [] [] t1396 = true := by
  decide +kernel
def t1395 : CertTree := (.advance 1 3 t5288)
theorem t1395_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,0,3,0,2] [] [] t1395 = true := by
  dsimp only [t1395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5288_ok]
  decide +kernel
def t1394 : CertTree := (.branch false t5281 [(1,t5282),(3,t5283),(4,t5284),(5,t5285),(6,t5286),(8,t5287)])
theorem t1394_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,0,3,0,2] [] [] t1394 = true := by
  dsimp only [t1394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5281_ok,t5282_ok,t5283_ok,t5284_ok,t5285_ok,t5286_ok,t5287_ok]
  decide +kernel
end Pure11L72
