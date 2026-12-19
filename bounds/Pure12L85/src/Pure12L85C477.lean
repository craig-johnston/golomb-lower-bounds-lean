import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201810 : CertTree := (.conflictDup 3 6 8 11)
theorem t201810_ok : checkTreeNode 12 85 15 [1,2,0,10,9,7,6,5,14,8,4] [] [] t201810 = true := by
  decide +kernel
def t201809 : CertTree := (.conflictDup 0 4 4 8)
theorem t201809_ok : checkTreeNode 12 85 15 [1,2,14,10,9,7,6,5,0,8,4] [] [] t201809 = true := by
  decide +kernel
def t201808 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201808_ok : checkTreeNode 12 85 15 [1,2,0,10,9,7,6,5,0,8,4] [14] [] t201808 = true := by
  decide +kernel
def t201807 : CertTree := (.conflictDup 3 6 8 11)
theorem t201807_ok : checkTreeNode 12 85 15 [1,2,0,9,10,7,6,5,14,8,4] [] [] t201807 = true := by
  decide +kernel
def t201806 : CertTree := (.conflictDup 2 4 4 7)
theorem t201806_ok : checkTreeNode 12 85 15 [1,2,14,9,10,7,6,5,0,8,4] [] [] t201806 = true := by
  decide +kernel
def t201805 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201805_ok : checkTreeNode 12 85 15 [1,2,0,9,10,7,6,5,0,8,4] [14] [] t201805 = true := by
  decide +kernel
def t187107 : CertTree := (.conflictDup 6 8 8 11)
theorem t187107_ok : checkTreeNode 12 85 14 [1,2,0,10,7,9,13,5,6,8,4] [] [] t187107 = true := by
  decide +kernel
def t187106 : CertTree := (.conflictDup 2 4 7 11)
theorem t187106_ok : checkTreeNode 12 85 14 [1,2,13,10,7,9,0,5,6,8,4] [] [] t187106 = true := by
  decide +kernel
def t187105 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187105_ok : checkTreeNode 12 85 14 [1,2,0,10,7,9,0,5,6,8,4] [13] [] t187105 = true := by
  decide +kernel
def t187104 : CertTree := (.conflictDup 6 8 8 11)
theorem t187104_ok : checkTreeNode 12 85 14 [1,2,0,9,7,10,13,5,6,8,4] [] [] t187104 = true := by
  decide +kernel
def t187103 : CertTree := (.conflictDup 0 3 3 5)
theorem t187103_ok : checkTreeNode 12 85 14 [1,2,13,9,7,10,0,5,6,8,4] [] [] t187103 = true := by
  decide +kernel
def t187102 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187102_ok : checkTreeNode 12 85 14 [1,2,0,9,7,10,0,5,6,8,4] [13] [] t187102 = true := by
  decide +kernel
def t187101 : CertTree := (.branch false t201808 [(2,t201809),(8,t201810)])
theorem t187101_ok : checkTreeNode 12 85 14 [1,2,0,10,9,7,6,5,0,8,4] [] [] t187101 = true := by
  dsimp only [t187101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201808_ok,t201809_ok,t201810_ok]
  decide +kernel
def t187100 : CertTree := (.branch false t201805 [(2,t201806),(8,t201807)])
theorem t187100_ok : checkTreeNode 12 85 14 [1,2,0,9,10,7,6,5,0,8,4] [] [] t187100 = true := by
  dsimp only [t187100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201805_ok,t201806_ok,t201807_ok]
  decide +kernel
def t159156 : CertTree := (.conflictDup 3 5 6 8)
theorem t159156_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,12,5,6,10,4] [] [] t159156 = true := by
  decide +kernel
def t159155 : CertTree := (.conflictDup 1 3 9 11)
theorem t159155_ok : checkTreeNode 12 85 13 [1,2,12,9,8,7,0,5,6,10,4] [] [] t159155 = true := by
  decide +kernel
def t159154 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159154_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,0,5,6,10,4] [12] [] t159154 = true := by
  decide +kernel
def t159153 : CertTree := (.branch false t187105 [(2,t187106),(6,t187107)])
theorem t159153_ok : checkTreeNode 12 85 13 [1,2,0,10,7,9,0,5,6,8,4] [] [] t159153 = true := by
  dsimp only [t159153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187105_ok,t187106_ok,t187107_ok]
  decide +kernel
def t159152 : CertTree := (.branch false t187102 [(2,t187103),(6,t187104)])
theorem t159152_ok : checkTreeNode 12 85 13 [1,2,0,9,7,10,0,5,6,8,4] [] [] t159152 = true := by
  dsimp only [t159152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187102_ok,t187103_ok,t187104_ok]
  decide +kernel
def t159151 : CertTree := (.conflictDup 5 7 7 10)
theorem t159151_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,12,5,6,10,4] [] [] t159151 = true := by
  decide +kernel
def t159150 : CertTree := (.conflictDup 1 3 9 11)
theorem t159150_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,0,5,6,10,4] [] [] t159150 = true := by
  decide +kernel
def t159149 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159149_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,0,5,6,10,4] [12] [] t159149 = true := by
  decide +kernel
def t159148 : CertTree := (.advance 5 7 t187101)
theorem t159148_ok : checkTreeNode 12 85 13 [1,2,0,10,9,7,6,5,0,8,4] [] [] t159148 = true := by
  dsimp only [t159148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187101_ok]
  decide +kernel
def t159147 : CertTree := (.advance 5 7 t187100)
theorem t159147_ok : checkTreeNode 12 85 13 [1,2,0,9,10,7,6,5,0,8,4] [] [] t159147 = true := by
  dsimp only [t159147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187100_ok]
  decide +kernel
def t120158 : CertTree := (.branch false t159154 [(2,t159155),(6,t159156)])
theorem t120158_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,5,6,10,4] [] [] t120158 = true := by
  dsimp only [t120158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159154_ok,t159155_ok,t159156_ok]
  decide +kernel
def t120157 : CertTree := (.advance 9 11 t159153)
theorem t120157_ok : checkTreeNode 12 85 12 [1,2,0,10,7,9,0,5,6,8,4] [] [] t120157 = true := by
  dsimp only [t120157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159153_ok]
  decide +kernel
def t120156 : CertTree := (.advance 9 11 t159152)
theorem t120156_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,0,5,6,8,4] [] [] t120156 = true := by
  dsimp only [t120156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159152_ok]
  decide +kernel
def t120155 : CertTree := (.branch false t159149 [(2,t159150),(6,t159151)])
theorem t120155_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,5,6,10,4] [] [] t120155 = true := by
  dsimp only [t120155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159149_ok,t159150_ok,t159151_ok]
  decide +kernel
def t120154 : CertTree := (.advance 9 11 t159148)
theorem t120154_ok : checkTreeNode 12 85 12 [1,2,0,10,9,7,6,5,0,8,4] [] [] t120154 = true := by
  dsimp only [t120154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159148_ok]
  decide +kernel
def t120153 : CertTree := (.advance 9 11 t159147)
theorem t120153_ok : checkTreeNode 12 85 12 [1,2,0,9,10,7,6,5,0,8,4] [] [] t120153 = true := by
  dsimp only [t120153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159147_ok]
  decide +kernel
def t82944 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82944_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,10,5,6,8,4] [] [] t82944 = true := by
  decide +kernel
def t82943 : CertTree := (.conflictDup 3 5 7 10)
theorem t82943_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,0,5,6,8,4] [] [] t82943 = true := by
  decide +kernel
def t82942 : CertTree := (.conflictDup 1 3 9 11)
theorem t82942_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,0,5,6,8,4] [] [] t82942 = true := by
  decide +kernel
def t82941 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82941_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,0,5,6,8,4] [10] [] t82941 = true := by
  decide +kernel
def t82940 : CertTree := (.advance 7 9 t120158)
theorem t82940_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,5,6,10,4] [] [] t82940 = true := by
  dsimp only [t82940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120158_ok]
  decide +kernel
def t82939 : CertTree := (.conflictDup 4 6 6 8)
theorem t82939_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,10,5,6,0,4] [] [] t82939 = true := by
  decide +kernel
def t82938 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t82938_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,0,5,6,0,4] [] [] t82938 = true := by
  decide +kernel
def t82937 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82937_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,5,6,0,4] [10] [] t82937 = true := by
  decide +kernel
def t82936 : CertTree := (.conflictDup 4 6 8 10)
theorem t82936_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,5,6,10,4] [] [] t82936 = true := by
  decide +kernel
def t82935 : CertTree := (.conflictDup 3 5 5 7)
theorem t82935_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,10,5,6,0,4] [] [] t82935 = true := by
  decide +kernel
def t82934 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t82934_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,0,5,6,0,4] [] [] t82934 = true := by
  decide +kernel
def t82933 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82933_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,5,6,0,4] [10] [] t82933 = true := by
  decide +kernel
def t82932 : CertTree := (.conflictDup 5 7 7 10)
theorem t82932_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,10,5,6,8,4] [] [] t82932 = true := by
  decide +kernel
def t82931 : CertTree := (.advance 7 9 t120157)
theorem t82931_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,0,5,6,8,4] [] [] t82931 = true := by
  dsimp only [t82931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120157_ok]
  decide +kernel
def t82930 : CertTree := (.conflictDup 1 3 9 11)
theorem t82930_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,0,5,6,8,4] [] [] t82930 = true := by
  decide +kernel
def t82929 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82929_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,0,5,6,8,4] [10] [] t82929 = true := by
  decide +kernel
def t82928 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82928_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,10,5,6,8,4] [] [] t82928 = true := by
  decide +kernel
def t82927 : CertTree := (.advance 7 9 t120156)
theorem t82927_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,0,5,6,8,4] [] [] t82927 = true := by
  dsimp only [t82927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120156_ok]
  decide +kernel
def t82926 : CertTree := (.conflictDup 1 3 9 11)
theorem t82926_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,0,5,6,8,4] [] [] t82926 = true := by
  decide +kernel
def t82925 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t82925_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,0,5,6,8,4] [10] [] t82925 = true := by
  decide +kernel
def t82924 : CertTree := (.conflictDup 3 5 8 10)
theorem t82924_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,5,6,10,4] [] [] t82924 = true := by
  decide +kernel
def t82923 : CertTree := (.conflictDup 4 6 6 8)
theorem t82923_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,10,5,6,0,4] [] [] t82923 = true := by
  decide +kernel
def t82922 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t82922_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,0,5,6,0,4] [] [] t82922 = true := by
  decide +kernel
def t82921 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82921_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,5,6,0,4] [10] [] t82921 = true := by
  decide +kernel
def t82920 : CertTree := (.conflictDup 4 6 8 10)
theorem t82920_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,5,6,10,4] [] [] t82920 = true := by
  decide +kernel
def t82919 : CertTree := (.conflictDup 3 5 6 8)
theorem t82919_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,10,5,6,0,4] [] [] t82919 = true := by
  decide +kernel
def t82918 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t82918_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,0,5,6,0,4] [] [] t82918 = true := by
  decide +kernel
def t82917 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82917_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,5,6,0,4] [10] [] t82917 = true := by
  decide +kernel
def t82916 : CertTree := (.conflictDup 3 5 8 10)
theorem t82916_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,5,6,10,4] [] [] t82916 = true := by
  decide +kernel
def t82915 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t82915_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,10,5,6,0,4] [] [] t82915 = true := by
  decide +kernel
def t82914 : CertTree := (.conflictDup 2 4 4 6)
theorem t82914_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,0,5,6,0,4] [] [] t82914 = true := by
  decide +kernel
def t82913 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82913_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,5,6,0,4] [10] [] t82913 = true := by
  decide +kernel
def t82912 : CertTree := (.advance 7 9 t120155)
theorem t82912_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,5,6,10,4] [] [] t82912 = true := by
  dsimp only [t82912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120155_ok]
  decide +kernel
def t82911 : CertTree := (.conflictDup 3 5 6 8)
theorem t82911_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,10,5,6,0,4] [] [] t82911 = true := by
  decide +kernel
def t82910 : CertTree := (.conflictDup 2 4 4 6)
theorem t82910_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,0,5,6,0,4] [] [] t82910 = true := by
  decide +kernel
def t82909 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82909_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,5,6,0,4] [10] [] t82909 = true := by
  decide +kernel
def t82908 : CertTree := (.conflictDup 4 7 8 11)
theorem t82908_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,6,5,10,8,4] [] [] t82908 = true := by
  decide +kernel
def t82907 : CertTree := (.advance 6 8 t120154)
theorem t82907_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,6,5,0,8,4] [] [] t82907 = true := by
  dsimp only [t82907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120154_ok]
  decide +kernel
def t82906 : CertTree := (.conflictDup 1 3 9 11)
theorem t82906_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,6,5,0,8,4] [] [] t82906 = true := by
  decide +kernel
def t82905 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82905_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,6,5,0,8,4] [10] [] t82905 = true := by
  decide +kernel
def t82904 : CertTree := (.conflictDup 5 8 8 10)
theorem t82904_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,6,5,10,8,4] [] [] t82904 = true := by
  decide +kernel
def t82903 : CertTree := (.advance 6 8 t120153)
theorem t82903_ok : checkTreeNode 12 85 11 [1,2,0,9,10,7,6,5,0,8,4] [] [] t82903 = true := by
  dsimp only [t82903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120153_ok]
  decide +kernel
def t82902 : CertTree := (.conflictDup 1 3 9 11)
theorem t82902_ok : checkTreeNode 12 85 11 [1,2,10,9,0,7,6,5,0,8,4] [] [] t82902 = true := by
  decide +kernel
def t82901 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82901_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,6,5,0,8,4] [10] [] t82901 = true := by
  decide +kernel
def t82900 : CertTree := (.conflictDup 4 7 8 11)
theorem t82900_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,5,10,8,4] [] [] t82900 = true := by
  decide +kernel
def t82899 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82899_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,6,5,0,8,4] [] [] t82899 = true := by
  decide +kernel
def t82898 : CertTree := (.conflictDup 1 3 9 11)
theorem t82898_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,6,5,0,8,4] [] [] t82898 = true := by
  decide +kernel
def t82897 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82897_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,5,0,8,4] [10] [] t82897 = true := by
  decide +kernel
def t82896 : CertTree := (.conflictDup 5 8 8 10)
theorem t82896_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,5,10,9,4] [] [] t82896 = true := by
  decide +kernel
def t82895 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82895_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,6,5,0,9,4] [] [] t82895 = true := by
  decide +kernel
def t82894 : CertTree := (.conflictDup 0 3 9 11)
theorem t82894_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,6,5,0,9,4] [] [] t82894 = true := by
  decide +kernel
def t82893 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82893_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,5,0,9,4] [10] [] t82893 = true := by
  decide +kernel
def t82892 : CertTree := (.conflictDup 5 7 7 9)
theorem t82892_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,5,10,8,4] [] [] t82892 = true := by
  decide +kernel
def t82891 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82891_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,6,5,0,8,4] [] [] t82891 = true := by
  decide +kernel
def t82890 : CertTree := (.conflictDup 1 3 9 11)
theorem t82890_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,6,5,0,8,4] [] [] t82890 = true := by
  decide +kernel
def t82889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82889_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,5,0,8,4] [10] [] t82889 = true := by
  decide +kernel
def t82888 : CertTree := (.conflictDup 5 8 8 10)
theorem t82888_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,5,10,9,4] [] [] t82888 = true := by
  decide +kernel
def t82887 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t82887_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,6,5,0,9,4] [] [] t82887 = true := by
  decide +kernel
def t82886 : CertTree := (.conflictDup 0 3 9 11)
theorem t82886_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,6,5,0,9,4] [] [] t82886 = true := by
  decide +kernel
def t82885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82885_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,5,0,9,4] [10] [] t82885 = true := by
  decide +kernel
def t47226 : CertTree := (.conflictDup 6 8 8 10)
theorem t47226_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,9,5,6,8,4] [] [] t47226 = true := by
  decide +kernel
def t47225 : CertTree := (.branch false t82941 [(2,t82942),(3,t82943),(6,t82944)])
theorem t47225_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,0,5,6,8,4] [] [] t47225 = true := by
  dsimp only [t47225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82941_ok,t82942_ok,t82943_ok,t82944_ok]
  decide +kernel
def t47224 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t47224_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,0,5,6,8,4] [] [] t47224 = true := by
  decide +kernel
def t47223 : CertTree := (.conflictDup 0 3 9 11)
theorem t47223_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,0,5,6,8,4] [] [] t47223 = true := by
  decide +kernel
def t47222 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47222_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,0,5,6,8,4] [9] [] t47222 = true := by
  decide +kernel
def t47221 : CertTree := (.conflictDup 4 6 8 10)
theorem t47221_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,6,9,4] [] [] t47221 = true := by
  decide +kernel
def t47220 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t47220_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,5,6,0,4] [] [] t47220 = true := by
  decide +kernel
def t47219 : CertTree := (.branch false t82937 [(2,t82938),(6,t82939),(9,t82940)])
theorem t47219_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,5,6,0,4] [] [] t47219 = true := by
  dsimp only [t47219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82937_ok,t82938_ok,t82939_ok,t82940_ok]
  decide +kernel
def t47218 : CertTree := (.conflictDup 1 3 7 9)
theorem t47218_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,5,6,0,4] [] [] t47218 = true := by
  decide +kernel
def t47217 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47217_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,6,0,4] [9] [] t47217 = true := by
  decide +kernel
def t47216 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t47216_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,6,9,4] [] [] t47216 = true := by
  decide +kernel
def t47215 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47215_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,5,6,0,4] [] [] t47215 = true := by
  decide +kernel
def t47214 : CertTree := (.branch false t82933 [(2,t82934),(6,t82935),(9,t82936)])
theorem t47214_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,5,6,0,4] [] [] t47214 = true := by
  dsimp only [t47214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82933_ok,t82934_ok,t82935_ok,t82936_ok]
  decide +kernel
def t47213 : CertTree := (.conflictDup 1 3 7 9)
theorem t47213_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,5,6,0,4] [] [] t47213 = true := by
  decide +kernel
def t47212 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47212_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,6,0,4] [9] [] t47212 = true := by
  decide +kernel
def t47211 : CertTree := (.conflictDup 6 8 8 10)
theorem t47211_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,9,5,6,8,4] [] [] t47211 = true := by
  decide +kernel
def t47210 : CertTree := (.branch false t82929 [(2,t82930),(3,t82931),(6,t82932)])
theorem t47210_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,0,5,6,8,4] [] [] t47210 = true := by
  dsimp only [t47210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82929_ok,t82930_ok,t82931_ok,t82932_ok]
  decide +kernel
def t47209 : CertTree := (.branch false t82925 [(2,t82926),(5,t82927),(6,t82928)])
theorem t47209_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,0,5,6,8,4] [] [] t47209 = true := by
  dsimp only [t47209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82925_ok,t82926_ok,t82927_ok,t82928_ok]
  decide +kernel
def t47208 : CertTree := (.conflictDup 0 3 9 11)
theorem t47208_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,0,5,6,8,4] [] [] t47208 = true := by
  decide +kernel
def t47207 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t47207_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,0,5,6,8,4] [9] [] t47207 = true := by
  decide +kernel
def t47206 : CertTree := (.conflictDup 4 6 8 10)
theorem t47206_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,6,9,4] [] [] t47206 = true := by
  decide +kernel
def t47205 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t47205_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,5,6,0,4] [] [] t47205 = true := by
  decide +kernel
def t47204 : CertTree := (.branch false t82921 [(2,t82922),(6,t82923),(9,t82924)])
theorem t47204_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,5,6,0,4] [] [] t47204 = true := by
  dsimp only [t47204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82921_ok,t82922_ok,t82923_ok,t82924_ok]
  decide +kernel
def t47203 : CertTree := (.conflictDup 1 3 7 9)
theorem t47203_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,5,6,0,4] [] [] t47203 = true := by
  decide +kernel
def t47202 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47202_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,6,0,4] [9] [] t47202 = true := by
  decide +kernel
def t47201 : CertTree := (.conflictDup 3 5 8 10)
theorem t47201_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,6,9,4] [] [] t47201 = true := by
  decide +kernel
def t47200 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47200_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,5,6,0,4] [] [] t47200 = true := by
  decide +kernel
def t47199 : CertTree := (.branch false t82917 [(2,t82918),(6,t82919),(9,t82920)])
theorem t47199_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,5,6,0,4] [] [] t47199 = true := by
  dsimp only [t47199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82917_ok,t82918_ok,t82919_ok,t82920_ok]
  decide +kernel
def t47198 : CertTree := (.conflictDup 1 3 7 9)
theorem t47198_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,5,6,0,4] [] [] t47198 = true := by
  decide +kernel
def t47197 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47197_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,6,0,4] [9] [] t47197 = true := by
  decide +kernel
def t47196 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t47196_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,6,9,4] [] [] t47196 = true := by
  decide +kernel
def t47195 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47195_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,5,6,0,4] [] [] t47195 = true := by
  decide +kernel
def t47194 : CertTree := (.branch false t82913 [(2,t82914),(6,t82915),(9,t82916)])
theorem t47194_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,5,6,0,4] [] [] t47194 = true := by
  dsimp only [t47194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82913_ok,t82914_ok,t82915_ok,t82916_ok]
  decide +kernel
def t47193 : CertTree := (.conflictDup 1 3 7 9)
theorem t47193_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,5,6,0,4] [] [] t47193 = true := by
  decide +kernel
def t47192 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47192_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,6,0,4] [9] [] t47192 = true := by
  decide +kernel
def t47191 : CertTree := (.conflictDup 3 5 8 10)
theorem t47191_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,6,9,4] [] [] t47191 = true := by
  decide +kernel
def t47190 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47190_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,5,6,0,4] [] [] t47190 = true := by
  decide +kernel
def t47189 : CertTree := (.branch false t82909 [(2,t82910),(6,t82911),(9,t82912)])
theorem t47189_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,5,6,0,4] [] [] t47189 = true := by
  dsimp only [t47189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82909_ok,t82910_ok,t82911_ok,t82912_ok]
  decide +kernel
def t47188 : CertTree := (.conflictDup 1 3 7 9)
theorem t47188_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,5,6,0,4] [] [] t47188 = true := by
  decide +kernel
def t47187 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47187_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,6,0,4] [9] [] t47187 = true := by
  decide +kernel
def t47186 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t47186_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,6,5,9,8,4] [] [] t47186 = true := by
  decide +kernel
def t47185 : CertTree := (.branch false t82905 [(2,t82906),(3,t82907),(8,t82908)])
theorem t47185_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,6,5,0,8,4] [] [] t47185 = true := by
  dsimp only [t47185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82905_ok,t82906_ok,t82907_ok,t82908_ok]
  decide +kernel
def t47184 : CertTree := (.branch false t82901 [(2,t82902),(4,t82903),(8,t82904)])
theorem t47184_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,6,5,0,8,4] [] [] t47184 = true := by
  dsimp only [t47184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82901_ok,t82902_ok,t82903_ok,t82904_ok]
  decide +kernel
def t47183 : CertTree := (.conflictDup 0 3 9 11)
theorem t47183_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,6,5,0,8,4] [] [] t47183 = true := by
  decide +kernel
def t47182 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t47182_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,6,5,0,8,4] [9] [] t47182 = true := by
  decide +kernel
def t47181 : CertTree := (.conflictDup 5 7 9 11)
theorem t47181_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,5,0,9,4] [] [] t47181 = true := by
  decide +kernel
def t47180 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47180_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,5,9,0,4] [] [] t47180 = true := by
  decide +kernel
def t47179 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t47179_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,6,5,0,0,4] [] [] t47179 = true := by
  decide +kernel
def t47178 : CertTree := (.conflictDup 1 3 6 8)
theorem t47178_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,6,5,0,0,4] [] [] t47178 = true := by
  decide +kernel
def t47177 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t47177_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,5,0,0,4] [9] [] t47177 = true := by
  decide +kernel
def t47176 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t47176_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,5,9,8,4] [] [] t47176 = true := by
  decide +kernel
def t47175 : CertTree := (.branch false t82897 [(2,t82898),(3,t82899),(8,t82900)])
theorem t47175_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,6,5,0,8,4] [] [] t47175 = true := by
  dsimp only [t47175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82897_ok,t82898_ok,t82899_ok,t82900_ok]
  decide +kernel
def t47174 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t47174_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,6,5,0,8,4] [] [] t47174 = true := by
  decide +kernel
def t47173 : CertTree := (.conflictDup 0 3 9 11)
theorem t47173_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,6,5,0,8,4] [] [] t47173 = true := by
  decide +kernel
def t47172 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47172_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,5,0,8,4] [9] [] t47172 = true := by
  decide +kernel
def t47171 : CertTree := (.branch false t82893 [(2,t82894),(3,t82895),(8,t82896)])
theorem t47171_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,5,0,9,4] [] [] t47171 = true := by
  dsimp only [t47171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82893_ok,t82894_ok,t82895_ok,t82896_ok]
  decide +kernel
def t47170 : CertTree := (.conflictDup 5 7 7 9)
theorem t47170_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,5,9,0,4] [] [] t47170 = true := by
  decide +kernel
def t47169 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t47169_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,6,5,0,0,4] [] [] t47169 = true := by
  decide +kernel
def t47168 : CertTree := (.conflictDup 1 3 6 8)
theorem t47168_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,6,5,0,0,4] [] [] t47168 = true := by
  decide +kernel
def t47167 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t47167_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,5,0,0,4] [9] [] t47167 = true := by
  decide +kernel
def t47166 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47166_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,5,9,8,4] [] [] t47166 = true := by
  decide +kernel
def t47165 : CertTree := (.branch false t82889 [(2,t82890),(4,t82891),(8,t82892)])
theorem t47165_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,6,5,0,8,4] [] [] t47165 = true := by
  dsimp only [t47165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82889_ok,t82890_ok,t82891_ok,t82892_ok]
  decide +kernel
def t47164 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t47164_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,6,5,0,8,4] [] [] t47164 = true := by
  decide +kernel
def t47163 : CertTree := (.conflictDup 0 3 9 11)
theorem t47163_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,6,5,0,8,4] [] [] t47163 = true := by
  decide +kernel
def t47162 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47162_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,5,0,8,4] [9] [] t47162 = true := by
  decide +kernel
def t47161 : CertTree := (.branch false t82885 [(2,t82886),(4,t82887),(8,t82888)])
theorem t47161_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,5,0,9,4] [] [] t47161 = true := by
  dsimp only [t47161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82885_ok,t82886_ok,t82887_ok,t82888_ok]
  decide +kernel
def t47160 : CertTree := (.conflictDup 5 7 7 9)
theorem t47160_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,5,9,0,4] [] [] t47160 = true := by
  decide +kernel
def t47159 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t47159_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,6,5,0,0,4] [] [] t47159 = true := by
  decide +kernel
def t47158 : CertTree := (.conflictDup 1 3 6 8)
theorem t47158_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,6,5,0,0,4] [] [] t47158 = true := by
  decide +kernel
def t47157 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t47157_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,5,0,0,4] [9] [] t47157 = true := by
  decide +kernel
def t23984 : CertTree := (.branch false t47222 [(2,t47223),(3,t47224),(4,t47225),(6,t47226)])
theorem t23984_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,6,8,4] [] [] t23984 = true := by
  dsimp only [t23984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47222_ok,t47223_ok,t47224_ok,t47225_ok,t47226_ok]
  decide +kernel
def t23983 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23983_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,5,6,0,4] [] [] t23983 = true := by
  decide +kernel
def t23982 : CertTree := (.branch false t47217 [(2,t47218),(3,t47219),(6,t47220),(9,t47221)])
theorem t23982_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,5,6,0,4] [] [] t23982 = true := by
  dsimp only [t23982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47217_ok,t47218_ok,t47219_ok,t47220_ok,t47221_ok]
  decide +kernel
def t23981 : CertTree := (.branch false t47212 [(2,t47213),(4,t47214),(6,t47215),(9,t47216)])
theorem t23981_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,5,6,0,4] [] [] t23981 = true := by
  dsimp only [t23981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47212_ok,t47213_ok,t47214_ok,t47215_ok,t47216_ok]
  decide +kernel
def t23980 : CertTree := (.conflictDup 0 3 7 9)
theorem t23980_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,5,6,0,4] [] [] t23980 = true := by
  decide +kernel
def t23979 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t23979_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,6,0,4] [8] [] t23979 = true := by
  decide +kernel
def t23978 : CertTree := (.branch false t47207 [(2,t47208),(3,t47209),(5,t47210),(6,t47211)])
theorem t23978_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,6,8,4] [] [] t23978 = true := by
  dsimp only [t23978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47207_ok,t47208_ok,t47209_ok,t47210_ok,t47211_ok]
  decide +kernel
def t23977 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23977_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,5,6,0,4] [] [] t23977 = true := by
  decide +kernel
def t23976 : CertTree := (.branch false t47202 [(2,t47203),(3,t47204),(6,t47205),(9,t47206)])
theorem t23976_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,5,6,0,4] [] [] t23976 = true := by
  dsimp only [t23976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47202_ok,t47203_ok,t47204_ok,t47205_ok,t47206_ok]
  decide +kernel
def t23975 : CertTree := (.branch false t47197 [(2,t47198),(5,t47199),(6,t47200),(9,t47201)])
theorem t23975_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,5,6,0,4] [] [] t23975 = true := by
  dsimp only [t23975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47197_ok,t47198_ok,t47199_ok,t47200_ok,t47201_ok]
  decide +kernel
def t23974 : CertTree := (.conflictDup 0 3 7 9)
theorem t23974_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,5,6,0,4] [] [] t23974 = true := by
  decide +kernel
def t23973 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t23973_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,6,0,4] [8] [] t23973 = true := by
  decide +kernel
def t23972 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] [])
theorem t23972_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,6,8,4] [] [] t23972 = true := by
  decide +kernel
def t23971 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23971_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,5,6,0,4] [] [] t23971 = true := by
  decide +kernel
def t23970 : CertTree := (.branch false t47192 [(2,t47193),(4,t47194),(6,t47195),(9,t47196)])
theorem t23970_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,5,6,0,4] [] [] t23970 = true := by
  dsimp only [t23970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47192_ok,t47193_ok,t47194_ok,t47195_ok,t47196_ok]
  decide +kernel
def t23969 : CertTree := (.branch false t47187 [(2,t47188),(5,t47189),(6,t47190),(9,t47191)])
theorem t23969_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,5,6,0,4] [] [] t23969 = true := by
  dsimp only [t23969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47187_ok,t47188_ok,t47189_ok,t47190_ok,t47191_ok]
  decide +kernel
def t23968 : CertTree := (.conflictDup 0 3 7 9)
theorem t23968_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,5,6,0,4] [] [] t23968 = true := by
  decide +kernel
def t23967 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t23967_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,6,0,4] [8] [] t23967 = true := by
  decide +kernel
def t23966 : CertTree := (.branch false t47182 [(2,t47183),(3,t47184),(4,t47185),(8,t47186)])
theorem t23966_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,5,0,8,4] [] [] t23966 = true := by
  dsimp only [t23966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47182_ok,t47183_ok,t47184_ok,t47185_ok,t47186_ok]
  decide +kernel
def t23965 : CertTree := (.conflictDup 5 7 7 9)
theorem t23965_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,5,8,0,4] [] [] t23965 = true := by
  decide +kernel
def t23964 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t23964_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,6,5,0,0,4] [] [] t23964 = true := by
  decide +kernel
def t23963 : CertTree := (.branch false t47177 [(2,t47178),(4,t47179),(8,t47180),(9,t47181)])
theorem t23963_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,6,5,0,0,4] [] [] t23963 = true := by
  dsimp only [t23963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47177_ok,t47178_ok,t47179_ok,t47180_ok,t47181_ok]
  decide +kernel
def t23962 : CertTree := (.conflictDup 0 3 6 8)
theorem t23962_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,6,5,0,0,4] [] [] t23962 = true := by
  decide +kernel
def t23961 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23961_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,5,0,0,4] [8] [] t23961 = true := by
  decide +kernel
def t23960 : CertTree := (.branch false t47172 [(2,t47173),(3,t47174),(5,t47175),(8,t47176)])
theorem t23960_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,5,0,8,4] [] [] t23960 = true := by
  dsimp only [t23960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47172_ok,t47173_ok,t47174_ok,t47175_ok,t47176_ok]
  decide +kernel
def t23959 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23959_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,5,8,0,4] [] [] t23959 = true := by
  decide +kernel
def t23958 : CertTree := (.branch false t47167 [(2,t47168),(3,t47169),(8,t47170),(9,t47171)])
theorem t23958_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,6,5,0,0,4] [] [] t23958 = true := by
  dsimp only [t23958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47167_ok,t47168_ok,t47169_ok,t47170_ok,t47171_ok]
  decide +kernel
def t23957 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23957_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,6,5,0,0,4] [] [] t23957 = true := by
  decide +kernel
def t23956 : CertTree := (.conflictDup 0 3 6 8)
theorem t23956_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,6,5,0,0,4] [] [] t23956 = true := by
  decide +kernel
def t23955 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23955_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,5,0,0,4] [8] [] t23955 = true := by
  decide +kernel
def t23954 : CertTree := (.branch false t47162 [(2,t47163),(4,t47164),(5,t47165),(8,t47166)])
theorem t23954_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,5,0,8,4] [] [] t23954 = true := by
  dsimp only [t23954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47162_ok,t47163_ok,t47164_ok,t47165_ok,t47166_ok]
  decide +kernel
def t23953 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23953_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,5,8,0,4] [] [] t23953 = true := by
  decide +kernel
def t23952 : CertTree := (.branch false t47157 [(2,t47158),(4,t47159),(8,t47160),(9,t47161)])
theorem t23952_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,6,5,0,0,4] [] [] t23952 = true := by
  dsimp only [t23952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47157_ok,t47158_ok,t47159_ok,t47160_ok,t47161_ok]
  decide +kernel
def t23951 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23951_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,6,5,0,0,4] [] [] t23951 = true := by
  decide +kernel
def t23950 : CertTree := (.conflictDup 0 3 6 8)
theorem t23950_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,6,5,0,0,4] [] [] t23950 = true := by
  decide +kernel
def t23949 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23949_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,5,0,0,4] [8] [] t23949 = true := by
  decide +kernel
def t11413 : CertTree := (.conflictDup 7 9 9 11)
theorem t11413_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,6,7,4] [] [] t11413 = true := by
  decide +kernel
def t11412 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11412_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,5,6,0,4] [] [] t11412 = true := by
  decide +kernel
def t11411 : CertTree := (.branch false t23979 [(2,t23980),(3,t23981),(4,t23982),(6,t23983),(9,t23984)])
theorem t11411_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,5,6,0,4] [] [] t11411 = true := by
  dsimp only [t11411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23979_ok,t23980_ok,t23981_ok,t23982_ok,t23983_ok,t23984_ok]
  decide +kernel
def t11410 : CertTree := (.branch false t23973 [(2,t23974),(3,t23975),(5,t23976),(6,t23977),(9,t23978)])
theorem t11410_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,5,6,0,4] [] [] t11410 = true := by
  dsimp only [t11410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23973_ok,t23974_ok,t23975_ok,t23976_ok,t23977_ok,t23978_ok]
  decide +kernel
def t11409 : CertTree := (.branch false t23967 [(2,t23968),(4,t23969),(5,t23970),(6,t23971),(9,t23972)])
theorem t11409_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,5,6,0,4] [] [] t11409 = true := by
  dsimp only [t11409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23967_ok,t23968_ok,t23969_ok,t23970_ok,t23971_ok,t23972_ok]
  decide +kernel
def t11408 : CertTree := (.dual 8 [(1,p 0x2e5a922d482689e68a41842082102),(1,p 0x2d4a1e6962108),(1,p 0x79a294a)] [])
theorem t11408_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,5,6,0,4] [] [] t11408 = true := by
  decide +kernel
def t11407 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t11407_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,6,0,4] [7] [] t11407 = true := by
  decide +kernel
def t11406 : CertTree := (.conflictDup 6 8 9 11)
theorem t11406_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,5,0,7,4] [] [] t11406 = true := by
  decide +kernel
def t11405 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11405_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,5,7,0,4] [] [] t11405 = true := by
  decide +kernel
def t11404 : CertTree := (.branch false t23961 [(2,t23962),(3,t23963),(4,t23964),(8,t23965),(9,t23966)])
theorem t11404_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,5,0,0,4] [] [] t11404 = true := by
  dsimp only [t11404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23961_ok,t23962_ok,t23963_ok,t23964_ok,t23965_ok,t23966_ok]
  decide +kernel
def t11403 : CertTree := (.branch false t23955 [(2,t23956),(3,t23957),(5,t23958),(8,t23959),(9,t23960)])
theorem t11403_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,5,0,0,4] [] [] t11403 = true := by
  dsimp only [t11403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23955_ok,t23956_ok,t23957_ok,t23958_ok,t23959_ok,t23960_ok]
  decide +kernel
def t11402 : CertTree := (.branch false t23949 [(2,t23950),(4,t23951),(5,t23952),(8,t23953),(9,t23954)])
theorem t11402_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,5,0,0,4] [] [] t11402 = true := by
  dsimp only [t11402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23949_ok,t23950_ok,t23951_ok,t23952_ok,t23953_ok,t23954_ok]
  decide +kernel
def t11401 : CertTree := (.dual 9998 [(476,p 0x2eb96940b49c9a268a41852082902),(476,p 0x2eb96940a49c9a268a41852082902),(953,p 0x5c94a47962108),(476,p 0xb5286962108)] [])
theorem t11401_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,5,0,0,4] [] [] t11401 = true := by
  decide +kernel
def t11400 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t11400_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,5,0,0,4] [7] [] t11400 = true := by
  decide +kernel
def t4589 : CertTree := (.dual 1 [(1,p 0xa52889e6962108)] [])
theorem t4589_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,5,0,4] [] [] t4589 = true := by
  decide +kernel
def t4588 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t4588_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,5,0,4] [6] [] t4588 = true := by
  decide +kernel
def t4586 : CertTree := (.branch false t11407 [(2,t11408),(3,t11409),(4,t11410),(5,t11411),(6,t11412),(9,t11413)])
theorem t4586_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,5,6,0,4] [] [] t4586 = true := by
  dsimp only [t4586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11407_ok,t11408_ok,t11409_ok,t11410_ok,t11411_ok,t11412_ok,t11413_ok]
  decide +kernel
def t4585 : CertTree := (.branch false t11400 [(2,t11401),(3,t11402),(4,t11403),(5,t11404),(8,t11405),(9,t11406)])
theorem t4585_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,5,0,0,4] [] [] t4585 = true := by
  dsimp only [t4585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11400_ok,t11401_ok,t11402_ok,t11403_ok,t11404_ok,t11405_ok,t11406_ok]
  decide +kernel
end Pure12L85
