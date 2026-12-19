import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228748 : CertTree := (.conflictDup 3 6 7 10)
theorem t228748_ok : checkTreeNode 11 72 17 [1,3,10,12,8,7,2,16,5,6] [] [] t228748 = true := by
  decide +kernel
def t228747 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t228747_ok : checkTreeNode 11 72 17 [1,3,10,12,8,7,2,0,5,6] [16] [] t228747 = true := by
  decide +kernel
def t228746 : CertTree := (.conflictDup 0 4 7 10)
theorem t228746_ok : checkTreeNode 11 72 17 [1,3,9,14,7,8,2,16,5,6] [] [] t228746 = true := by
  decide +kernel
def t228745 : CertTree := (.dual 1 [] [])
theorem t228745_ok : checkTreeNode 11 72 17 [1,3,9,14,7,8,2,0,5,6] [16] [] t228745 = true := by
  decide +kernel
def t228744 : CertTree := (.conflictDup 3 7 7 10)
theorem t228744_ok : checkTreeNode 11 72 17 [1,3,10,11,9,6,2,16,5,7] [] [] t228744 = true := by
  decide +kernel
def t228743 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228743_ok : checkTreeNode 11 72 17 [1,3,10,11,9,6,2,0,5,7] [16] [] t228743 = true := by
  decide +kernel
def t226292 : CertTree := (.branch false t228747 [(7,t228748)])
theorem t226292_ok : checkTreeNode 11 72 16 [1,3,10,12,8,7,2,0,5,6] [] [] t226292 = true := by
  dsimp only [t226292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228747_ok,t228748_ok]
  decide +kernel
def t226291 : CertTree := (.branch false t228745 [(7,t228746)])
theorem t226291_ok : checkTreeNode 11 72 16 [1,3,9,14,7,8,2,0,5,6] [] [] t226291 = true := by
  dsimp only [t226291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228745_ok,t228746_ok]
  decide +kernel
def t226290 : CertTree := (.conflictDup 0 4 7 9)
theorem t226290_ok : checkTreeNode 11 72 16 [1,3,9,7,14,8,2,15,5,6] [] [] t226290 = true := by
  decide +kernel
def t226289 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226289_ok : checkTreeNode 11 72 16 [1,3,9,7,14,8,2,0,5,6] [15] [] t226289 = true := by
  decide +kernel
def t226288 : CertTree := (.branch false t228743 [(7,t228744)])
theorem t226288_ok : checkTreeNode 11 72 16 [1,3,10,11,9,6,2,0,5,7] [] [] t226288 = true := by
  dsimp only [t226288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228743_ok,t228744_ok]
  decide +kernel
def t221382 : CertTree := (.advance 4 6 t226292)
theorem t221382_ok : checkTreeNode 11 72 15 [1,3,10,12,8,7,2,0,5,6] [] [] t221382 = true := by
  dsimp only [t221382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226292_ok]
  decide +kernel
def t221381 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221381_ok : checkTreeNode 11 72 15 [1,3,9,0,7,8,2,14,5,6] [] [] t221381 = true := by
  decide +kernel
def t221380 : CertTree := (.advance 4 6 t226291)
theorem t221380_ok : checkTreeNode 11 72 15 [1,3,9,14,7,8,2,0,5,6] [] [] t221380 = true := by
  dsimp only [t221380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226291_ok]
  decide +kernel
def t221379 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221379_ok : checkTreeNode 11 72 15 [1,3,9,0,7,8,2,0,5,6] [14] [] t221379 = true := by
  decide +kernel
def t221378 : CertTree := (.conflictDup 1 4 7 9)
theorem t221378_ok : checkTreeNode 11 72 15 [1,3,9,7,0,8,2,14,5,6] [] [] t221378 = true := by
  decide +kernel
def t221377 : CertTree := (.branch false t226289 [(7,t226290)])
theorem t221377_ok : checkTreeNode 11 72 15 [1,3,9,7,14,8,2,0,5,6] [] [] t221377 = true := by
  dsimp only [t221377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226289_ok,t226290_ok]
  decide +kernel
def t221376 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t221376_ok : checkTreeNode 11 72 15 [1,3,9,7,0,8,2,0,5,6] [14] [] t221376 = true := by
  decide +kernel
def t221375 : CertTree := (.advance 4 6 t226288)
theorem t221375_ok : checkTreeNode 11 72 15 [1,3,10,11,9,6,2,0,5,7] [] [] t221375 = true := by
  dsimp only [t221375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226288_ok]
  decide +kernel
def t210050 : CertTree := (.conflictDup 2 5 7 10)
theorem t210050_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,2,13,7,5] [] [] t210050 = true := by
  decide +kernel
def t210049 : CertTree := (.conflictDup 0 4 4 6)
theorem t210049_ok : checkTreeNode 11 72 14 [1,3,6,11,8,13,2,0,7,5] [] [] t210049 = true := by
  decide +kernel
def t210048 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210048_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,2,0,7,5] [13] [] t210048 = true := by
  decide +kernel
def t210047 : CertTree := (.advance 0 3 t221382)
theorem t210047_ok : checkTreeNode 11 72 14 [1,3,10,12,8,7,2,0,5,6] [] [] t210047 = true := by
  dsimp only [t210047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221382_ok]
  decide +kernel
def t210046 : CertTree := (.conflictDup 0 4 7 10)
theorem t210046_ok : checkTreeNode 11 72 14 [1,3,12,8,10,7,2,13,5,6] [] [] t210046 = true := by
  decide +kernel
def t210045 : CertTree := (.dual 12 [(1,p 0x1529071483094144208)] [])
theorem t210045_ok : checkTreeNode 11 72 14 [1,3,12,8,10,7,2,0,5,6] [13] [] t210045 = true := by
  decide +kernel
def t210044 : CertTree := (.branch false t221379 [(3,t221380),(7,t221381)])
theorem t210044_ok : checkTreeNode 11 72 14 [1,3,9,0,7,8,2,0,5,6] [] [] t210044 = true := by
  dsimp only [t210044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221379_ok,t221380_ok,t221381_ok]
  decide +kernel
def t210043 : CertTree := (.branch false t221376 [(4,t221377),(7,t221378)])
theorem t210043_ok : checkTreeNode 11 72 14 [1,3,9,7,0,8,2,0,5,6] [] [] t210043 = true := by
  dsimp only [t210043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221376_ok,t221377_ok,t221378_ok]
  decide +kernel
def t210042 : CertTree := (.advance 0 3 t221375)
theorem t210042_ok : checkTreeNode 11 72 14 [1,3,10,11,9,6,2,0,5,7] [] [] t210042 = true := by
  dsimp only [t210042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221375_ok]
  decide +kernel
def t210041 : CertTree := (.conflictDup 3 6 7 10)
theorem t210041_ok : checkTreeNode 11 72 14 [1,3,11,9,10,6,2,13,5,7] [] [] t210041 = true := by
  decide +kernel
def t210040 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t210040_ok : checkTreeNode 11 72 14 [1,3,11,9,10,6,2,0,5,7] [13] [] t210040 = true := by
  decide +kernel
def t188052 : CertTree := (.branch false t210048 [(5,t210049),(7,t210050)])
theorem t188052_ok : checkTreeNode 11 72 13 [1,3,6,11,8,0,2,0,7,5] [] [] t188052 = true := by
  dsimp only [t188052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210048_ok,t210049_ok,t210050_ok]
  decide +kernel
def t188051 : CertTree := (.conflictDup 1 4 7 9)
theorem t188051_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,2,12,8,5] [] [] t188051 = true := by
  decide +kernel
def t188050 : CertTree := (.conflictDup 0 4 4 7)
theorem t188050_ok : checkTreeNode 11 72 13 [1,3,6,11,7,12,2,0,8,5] [] [] t188050 = true := by
  decide +kernel
def t188049 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188049_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,2,0,8,5] [12] [] t188049 = true := by
  decide +kernel
def t188048 : CertTree := (.conflictDup 4 7 7 9)
theorem t188048_ok : checkTreeNode 11 72 13 [1,3,0,10,8,7,2,12,5,6] [] [] t188048 = true := by
  decide +kernel
def t188047 : CertTree := (.conflictDup 1 3 4 6)
theorem t188047_ok : checkTreeNode 11 72 13 [1,3,12,10,8,7,2,0,5,6] [] [] t188047 = true := by
  decide +kernel
def t188046 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c24418820c2),(2,p 0x21080e18c4)] [])
theorem t188046_ok : checkTreeNode 11 72 13 [1,3,0,10,8,7,2,0,5,6] [12] [] t188046 = true := by
  decide +kernel
def t188045 : CertTree := (.conflictDup 4 7 7 9)
theorem t188045_ok : checkTreeNode 11 72 13 [1,3,10,0,8,7,2,12,5,6] [] [] t188045 = true := by
  decide +kernel
def t188044 : CertTree := (.advance 1 3 t210047)
theorem t188044_ok : checkTreeNode 11 72 13 [1,3,10,12,8,7,2,0,5,6] [] [] t188044 = true := by
  dsimp only [t188044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210047_ok]
  decide +kernel
def t188043 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188043_ok : checkTreeNode 11 72 13 [1,3,10,0,8,7,2,0,5,6] [12] [] t188043 = true := by
  decide +kernel
def t188042 : CertTree := (.conflictDup 4 6 7 9)
theorem t188042_ok : checkTreeNode 11 72 13 [1,3,0,8,10,7,2,12,5,6] [] [] t188042 = true := by
  decide +kernel
def t188041 : CertTree := (.branch false t210045 [(7,t210046)])
theorem t188041_ok : checkTreeNode 11 72 13 [1,3,12,8,10,7,2,0,5,6] [] [] t188041 = true := by
  dsimp only [t188041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210045_ok,t210046_ok]
  decide +kernel
def t188040 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c24418820c2),(2,p 0x21080e18c4)] [])
theorem t188040_ok : checkTreeNode 11 72 13 [1,3,0,8,10,7,2,0,5,6] [12] [] t188040 = true := by
  decide +kernel
def t188039 : CertTree := (.conflictDup 0 3 6 8)
theorem t188039_ok : checkTreeNode 11 72 13 [1,3,10,8,0,7,2,12,5,6] [] [] t188039 = true := by
  decide +kernel
def t188038 : CertTree := (.conflictDup 1 4 4 7)
theorem t188038_ok : checkTreeNode 11 72 13 [1,3,10,8,12,7,2,0,5,6] [] [] t188038 = true := by
  decide +kernel
def t188037 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t188037_ok : checkTreeNode 11 72 13 [1,3,10,8,0,7,2,0,5,6] [12] [] t188037 = true := by
  decide +kernel
def t188036 : CertTree := (.conflictDup 4 6 7 10)
theorem t188036_ok : checkTreeNode 11 72 13 [1,3,0,9,7,12,2,8,5,6] [] [] t188036 = true := by
  decide +kernel
def t188035 : CertTree := (.conflictDup 2 4 6 10)
theorem t188035_ok : checkTreeNode 11 72 13 [1,3,12,9,7,0,2,8,5,6] [] [] t188035 = true := by
  decide +kernel
def t188034 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188034_ok : checkTreeNode 11 72 13 [1,3,0,9,7,0,2,8,5,6] [12] [] t188034 = true := by
  decide +kernel
def t188033 : CertTree := (.conflictDup 4 7 7 9)
theorem t188033_ok : checkTreeNode 11 72 13 [1,3,0,9,7,8,2,12,5,6] [] [] t188033 = true := by
  decide +kernel
def t188032 : CertTree := (.conflictDup 1 3 4 6)
theorem t188032_ok : checkTreeNode 11 72 13 [1,3,12,9,7,8,2,0,5,6] [] [] t188032 = true := by
  decide +kernel
def t188031 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c718828c2)] [])
theorem t188031_ok : checkTreeNode 11 72 13 [1,3,0,9,7,8,2,0,5,6] [12] [] t188031 = true := by
  decide +kernel
def t188030 : CertTree := (.advance 0 3 t210044)
theorem t188030_ok : checkTreeNode 11 72 13 [1,3,9,0,7,8,2,0,5,6] [] [] t188030 = true := by
  dsimp only [t188030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210044_ok]
  decide +kernel
def t188029 : CertTree := (.conflictDup 4 6 6 10)
theorem t188029_ok : checkTreeNode 11 72 13 [1,3,0,7,9,12,2,8,5,6] [] [] t188029 = true := by
  decide +kernel
def t188028 : CertTree := (.conflictDup 2 4 7 10)
theorem t188028_ok : checkTreeNode 11 72 13 [1,3,12,7,9,0,2,8,5,6] [] [] t188028 = true := by
  decide +kernel
def t188027 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188027_ok : checkTreeNode 11 72 13 [1,3,0,7,9,0,2,8,5,6] [12] [] t188027 = true := by
  decide +kernel
def t188026 : CertTree := (.conflictDup 4 6 7 9)
theorem t188026_ok : checkTreeNode 11 72 13 [1,3,0,7,9,8,2,12,5,6] [] [] t188026 = true := by
  decide +kernel
def t188025 : CertTree := (.conflictDup 2 4 4 7)
theorem t188025_ok : checkTreeNode 11 72 13 [1,3,12,7,9,8,2,0,5,6] [] [] t188025 = true := by
  decide +kernel
def t188024 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t188024_ok : checkTreeNode 11 72 13 [1,3,0,7,9,8,2,0,5,6] [12] [] t188024 = true := by
  decide +kernel
def t188023 : CertTree := (.advance 0 3 t210043)
theorem t188023_ok : checkTreeNode 11 72 13 [1,3,9,7,0,8,2,0,5,6] [] [] t188023 = true := by
  dsimp only [t188023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210043_ok]
  decide +kernel
def t188022 : CertTree := (.advance 1 3 t210042)
theorem t188022_ok : checkTreeNode 11 72 13 [1,3,10,11,9,6,2,0,5,7] [] [] t188022 = true := by
  dsimp only [t188022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210042_ok]
  decide +kernel
def t188021 : CertTree := (.branch false t210040 [(7,t210041)])
theorem t188021_ok : checkTreeNode 11 72 13 [1,3,11,9,10,6,2,0,5,7] [] [] t188021 = true := by
  dsimp only [t188021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210040_ok,t210041_ok]
  decide +kernel
def t157335 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t157335_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,2,11,7,5] [] [] t157335 = true := by
  decide +kernel
def t157334 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t157334_ok : checkTreeNode 11 72 12 [1,3,6,0,8,11,2,0,7,5] [] [] t157334 = true := by
  decide +kernel
def t157333 : CertTree := (.advance 8 10 t188052)
theorem t157333_ok : checkTreeNode 11 72 12 [1,3,6,11,8,0,2,0,7,5] [] [] t157333 = true := by
  dsimp only [t157333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188052_ok]
  decide +kernel
def t157332 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t157332_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,2,0,7,5] [11] [] t157332 = true := by
  decide +kernel
def t157331 : CertTree := (.conflictDup 6 8 8 10)
theorem t157331_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,2,11,8,5] [] [] t157331 = true := by
  decide +kernel
def t157330 : CertTree := (.conflictDup 5 7 8 10)
theorem t157330_ok : checkTreeNode 11 72 12 [1,3,6,0,7,11,2,0,8,5] [] [] t157330 = true := by
  decide +kernel
def t157329 : CertTree := (.branch false t188049 [(5,t188050),(7,t188051)])
theorem t157329_ok : checkTreeNode 11 72 12 [1,3,6,11,7,0,2,0,8,5] [] [] t157329 = true := by
  dsimp only [t157329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188049_ok,t188050_ok,t188051_ok]
  decide +kernel
def t157328 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t157328_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,2,0,8,5] [11] [] t157328 = true := by
  decide +kernel
def t157327 : CertTree := (.branch false t188046 [(2,t188047),(7,t188048)])
theorem t157327_ok : checkTreeNode 11 72 12 [1,3,0,10,8,7,2,0,5,6] [] [] t157327 = true := by
  dsimp only [t157327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188046_ok,t188047_ok,t188048_ok]
  decide +kernel
def t157326 : CertTree := (.branch false t188043 [(3,t188044),(7,t188045)])
theorem t157326_ok : checkTreeNode 11 72 12 [1,3,10,0,8,7,2,0,5,6] [] [] t157326 = true := by
  dsimp only [t157326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188043_ok,t188044_ok,t188045_ok]
  decide +kernel
def t157325 : CertTree := (.branch false t188040 [(2,t188041),(7,t188042)])
theorem t157325_ok : checkTreeNode 11 72 12 [1,3,0,8,10,7,2,0,5,6] [] [] t157325 = true := by
  dsimp only [t157325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188040_ok,t188041_ok,t188042_ok]
  decide +kernel
def t157324 : CertTree := (.branch false t188037 [(4,t188038),(7,t188039)])
theorem t157324_ok : checkTreeNode 11 72 12 [1,3,10,8,0,7,2,0,5,6] [] [] t157324 = true := by
  dsimp only [t157324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188037_ok,t188038_ok,t188039_ok]
  decide +kernel
def t157323 : CertTree := (.branch false t188034 [(2,t188035),(5,t188036)])
theorem t157323_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,2,8,5,6] [] [] t157323 = true := by
  dsimp only [t157323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188034_ok,t188035_ok,t188036_ok]
  decide +kernel
def t157322 : CertTree := (.branch false t188031 [(2,t188032),(7,t188033)])
theorem t157322_ok : checkTreeNode 11 72 12 [1,3,0,9,7,8,2,0,5,6] [] [] t157322 = true := by
  dsimp only [t157322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188031_ok,t188032_ok,t188033_ok]
  decide +kernel
def t157321 : CertTree := (.advance 1 3 t188030)
theorem t157321_ok : checkTreeNode 11 72 12 [1,3,9,0,7,8,2,0,5,6] [] [] t157321 = true := by
  dsimp only [t157321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188030_ok]
  decide +kernel
def t157320 : CertTree := (.branch false t188027 [(2,t188028),(5,t188029)])
theorem t157320_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,2,8,5,6] [] [] t157320 = true := by
  dsimp only [t157320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188027_ok,t188028_ok,t188029_ok]
  decide +kernel
def t157319 : CertTree := (.branch false t188024 [(2,t188025),(7,t188026)])
theorem t157319_ok : checkTreeNode 11 72 12 [1,3,0,7,9,8,2,0,5,6] [] [] t157319 = true := by
  dsimp only [t157319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188024_ok,t188025_ok,t188026_ok]
  decide +kernel
def t157318 : CertTree := (.advance 1 3 t188023)
theorem t157318_ok : checkTreeNode 11 72 12 [1,3,9,7,0,8,2,0,5,6] [] [] t157318 = true := by
  dsimp only [t157318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188023_ok]
  decide +kernel
def t157317 : CertTree := (.conflictDup 3 6 6 10)
theorem t157317_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,2,11,5,7] [] [] t157317 = true := by
  decide +kernel
def t157316 : CertTree := (.conflictDup 0 3 4 6)
theorem t157316_ok : checkTreeNode 11 72 12 [1,3,11,10,9,6,2,0,5,7] [] [] t157316 = true := by
  decide +kernel
def t157315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157315_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,2,0,5,7] [11] [] t157315 = true := by
  decide +kernel
def t157314 : CertTree := (.conflictDup 1 3 6 8)
theorem t157314_ok : checkTreeNode 11 72 12 [1,3,10,0,9,6,2,11,5,7] [] [] t157314 = true := by
  decide +kernel
def t157313 : CertTree := (.advance 8 10 t188022)
theorem t157313_ok : checkTreeNode 11 72 12 [1,3,10,11,9,6,2,0,5,7] [] [] t157313 = true := by
  dsimp only [t157313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188022_ok]
  decide +kernel
def t157312 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t157312_ok : checkTreeNode 11 72 12 [1,3,10,0,9,6,2,0,5,7] [11] [] t157312 = true := by
  decide +kernel
def t157311 : CertTree := (.conflictDup 4 6 7 9)
theorem t157311_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,2,11,5,7] [] [] t157311 = true := by
  decide +kernel
def t157310 : CertTree := (.advance 8 10 t188021)
theorem t157310_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,2,0,5,7] [] [] t157310 = true := by
  dsimp only [t157310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188021_ok]
  decide +kernel
def t157309 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157309_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,2,0,5,7] [11] [] t157309 = true := by
  decide +kernel
def t157308 : CertTree := (.conflictDup 0 4 7 10)
theorem t157308_ok : checkTreeNode 11 72 12 [1,3,10,9,0,6,2,11,5,7] [] [] t157308 = true := by
  decide +kernel
def t157307 : CertTree := (.conflictDup 2 4 4 7)
theorem t157307_ok : checkTreeNode 11 72 12 [1,3,10,9,11,6,2,0,5,7] [] [] t157307 = true := by
  decide +kernel
def t157306 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157306_ok : checkTreeNode 11 72 12 [1,3,10,9,0,6,2,0,5,7] [11] [] t157306 = true := by
  decide +kernel
def t157305 : CertTree := (.conflictDup 3 7 7 10)
theorem t157305_ok : checkTreeNode 11 72 12 [1,3,0,7,10,6,2,11,5,9] [] [] t157305 = true := by
  decide +kernel
def t157304 : CertTree := (.conflictDup 1 3 8 10)
theorem t157304_ok : checkTreeNode 11 72 12 [1,3,11,7,10,6,2,0,5,9] [] [] t157304 = true := by
  decide +kernel
def t157303 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157303_ok : checkTreeNode 11 72 12 [1,3,0,7,10,6,2,0,5,9] [11] [] t157303 = true := by
  decide +kernel
def t120333 : CertTree := (.branch false t157332 [(3,t157333),(5,t157334),(7,t157335)])
theorem t120333_ok : checkTreeNode 11 72 11 [1,3,6,0,8,0,2,0,7,5] [] [] t120333 = true := by
  dsimp only [t120333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157332_ok,t157333_ok,t157334_ok,t157335_ok]
  decide +kernel
def t120332 : CertTree := (.branch false t157328 [(3,t157329),(5,t157330),(7,t157331)])
theorem t120332_ok : checkTreeNode 11 72 11 [1,3,6,0,7,0,2,0,8,5] [] [] t120332 = true := by
  dsimp only [t120332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157328_ok,t157329_ok,t157330_ok,t157331_ok]
  decide +kernel
def t120331 : CertTree := (.conflictDup 5 7 7 9)
theorem t120331_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,2,7,5,6] [] [] t120331 = true := by
  decide +kernel
def t120330 : CertTree := (.conflictDup 3 5 7 10)
theorem t120330_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,2,7,5,6] [] [] t120330 = true := by
  decide +kernel
def t120329 : CertTree := (.conflictDup 2 4 7 10)
theorem t120329_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,2,7,5,6] [] [] t120329 = true := by
  decide +kernel
def t120328 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120328_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,2,7,5,6] [10] [] t120328 = true := by
  decide +kernel
def t120327 : CertTree := (.conflictDup 4 6 7 9)
theorem t120327_ok : checkTreeNode 11 72 11 [1,3,0,0,8,7,2,10,5,6] [] [] t120327 = true := by
  decide +kernel
def t120326 : CertTree := (.advance 8 10 t157327)
theorem t120326_ok : checkTreeNode 11 72 11 [1,3,0,10,8,7,2,0,5,6] [] [] t120326 = true := by
  dsimp only [t120326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157327_ok]
  decide +kernel
def t120325 : CertTree := (.advance 8 10 t157326)
theorem t120325_ok : checkTreeNode 11 72 11 [1,3,10,0,8,7,2,0,5,6] [] [] t120325 = true := by
  dsimp only [t120325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157326_ok]
  decide +kernel
def t120324 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120324_ok : checkTreeNode 11 72 11 [1,3,0,0,8,7,2,0,5,6] [10] [] t120324 = true := by
  decide +kernel
def t120323 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120323_ok : checkTreeNode 11 72 11 [1,3,0,8,0,7,2,10,5,6] [] [] t120323 = true := by
  decide +kernel
def t120322 : CertTree := (.advance 8 10 t157325)
theorem t120322_ok : checkTreeNode 11 72 11 [1,3,0,8,10,7,2,0,5,6] [] [] t120322 = true := by
  dsimp only [t120322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157325_ok]
  decide +kernel
def t120321 : CertTree := (.advance 8 10 t157324)
theorem t120321_ok : checkTreeNode 11 72 11 [1,3,10,8,0,7,2,0,5,6] [] [] t120321 = true := by
  dsimp only [t120321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157324_ok]
  decide +kernel
def t120320 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120320_ok : checkTreeNode 11 72 11 [1,3,0,8,0,7,2,0,5,6] [10] [] t120320 = true := by
  decide +kernel
def t120319 : CertTree := (.advance 8 10 t157323)
theorem t120319_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,2,8,5,6] [] [] t120319 = true := by
  dsimp only [t120319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157323_ok]
  decide +kernel
def t120318 : CertTree := (.advance 8 10 t157322)
theorem t120318_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,2,0,5,6] [] [] t120318 = true := by
  dsimp only [t120318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157322_ok]
  decide +kernel
def t120317 : CertTree := (.advance 8 10 t157321)
theorem t120317_ok : checkTreeNode 11 72 11 [1,3,9,0,7,8,2,0,5,6] [] [] t120317 = true := by
  dsimp only [t120317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157321_ok]
  decide +kernel
def t120316 : CertTree := (.conflictDup 0 4 7 10)
theorem t120316_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,2,10,5,6] [] [] t120316 = true := by
  decide +kernel
def t120315 : CertTree := (.conflictDup 1 3 5 7)
theorem t120315_ok : checkTreeNode 11 72 11 [1,3,9,8,7,10,2,0,5,6] [] [] t120315 = true := by
  decide +kernel
def t120314 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120314_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,2,0,5,6] [10] [] t120314 = true := by
  decide +kernel
def t120313 : CertTree := (.advance 8 10 t157320)
theorem t120313_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,2,8,5,6] [] [] t120313 = true := by
  dsimp only [t120313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157320_ok]
  decide +kernel
def t120312 : CertTree := (.advance 8 10 t157319)
theorem t120312_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,2,0,5,6] [] [] t120312 = true := by
  dsimp only [t120312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157319_ok]
  decide +kernel
def t120311 : CertTree := (.advance 8 10 t157318)
theorem t120311_ok : checkTreeNode 11 72 11 [1,3,9,7,0,8,2,0,5,6] [] [] t120311 = true := by
  dsimp only [t120311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157318_ok]
  decide +kernel
def t120310 : CertTree := (.conflictDup 3 5 7 9)
theorem t120310_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,2,10,5,6] [] [] t120310 = true := by
  decide +kernel
def t120309 : CertTree := (.conflictDup 1 3 5 7)
theorem t120309_ok : checkTreeNode 11 72 11 [1,3,9,7,8,10,2,0,5,6] [] [] t120309 = true := by
  decide +kernel
def t120308 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120308_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,2,0,5,6] [10] [] t120308 = true := by
  decide +kernel
def t120307 : CertTree := (.conflictDup 6 8 8 10)
theorem t120307_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,2,10,5,7] [] [] t120307 = true := by
  decide +kernel
def t120306 : CertTree := (.branch false t157315 [(2,t157316),(7,t157317)])
theorem t120306_ok : checkTreeNode 11 72 11 [1,3,0,10,9,6,2,0,5,7] [] [] t120306 = true := by
  dsimp only [t120306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157315_ok,t157316_ok,t157317_ok]
  decide +kernel
def t120305 : CertTree := (.branch false t157312 [(3,t157313),(7,t157314)])
theorem t120305_ok : checkTreeNode 11 72 11 [1,3,10,0,9,6,2,0,5,7] [] [] t120305 = true := by
  dsimp only [t120305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157312_ok,t157313_ok,t157314_ok]
  decide +kernel
def t120304 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120304_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,2,0,5,7] [10] [] t120304 = true := by
  decide +kernel
def t120303 : CertTree := (.conflictDup 6 8 8 10)
theorem t120303_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,2,10,5,7] [] [] t120303 = true := by
  decide +kernel
def t120302 : CertTree := (.branch false t157309 [(2,t157310),(7,t157311)])
theorem t120302_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,2,0,5,7] [] [] t120302 = true := by
  dsimp only [t120302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157309_ok,t157310_ok,t157311_ok]
  decide +kernel
def t120301 : CertTree := (.branch false t157306 [(4,t157307),(7,t157308)])
theorem t120301_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,2,0,5,7] [] [] t120301 = true := by
  dsimp only [t120301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157306_ok,t157307_ok,t157308_ok]
  decide +kernel
def t120300 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120300_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,2,0,5,7] [10] [] t120300 = true := by
  decide +kernel
def t120299 : CertTree := (.conflictDup 4 7 7 9)
theorem t120299_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,10,5,9] [] [] t120299 = true := by
  decide +kernel
def t120298 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120298_ok : checkTreeNode 11 72 11 [1,3,0,10,7,6,2,0,5,9] [] [] t120298 = true := by
  decide +kernel
def t120297 : CertTree := (.conflictDup 0 3 8 10)
theorem t120297_ok : checkTreeNode 11 72 11 [1,3,10,0,7,6,2,0,5,9] [] [] t120297 = true := by
  decide +kernel
def t120296 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120296_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,0,5,9] [10] [] t120296 = true := by
  decide +kernel
def t120295 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120295_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,10,5,9] [] [] t120295 = true := by
  decide +kernel
def t120294 : CertTree := (.branch false t157303 [(2,t157304),(7,t157305)])
theorem t120294_ok : checkTreeNode 11 72 11 [1,3,0,7,10,6,2,0,5,9] [] [] t120294 = true := by
  dsimp only [t120294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157303_ok,t157304_ok,t157305_ok]
  decide +kernel
def t120293 : CertTree := (.conflictDup 0 3 8 10)
theorem t120293_ok : checkTreeNode 11 72 11 [1,3,10,7,0,6,2,0,5,9] [] [] t120293 = true := by
  decide +kernel
def t120292 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120292_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,0,5,9] [10] [] t120292 = true := by
  decide +kernel
def t81811 : CertTree := (.advance 0 3 t120333)
theorem t81811_ok : checkTreeNode 11 72 10 [1,3,6,0,8,0,2,0,7,5] [] [] t81811 = true := by
  dsimp only [t81811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120333_ok]
  decide +kernel
def t81810 : CertTree := (.advance 0 3 t120332)
theorem t81810_ok : checkTreeNode 11 72 10 [1,3,6,0,7,0,2,0,8,5] [] [] t81810 = true := by
  dsimp only [t81810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120332_ok]
  decide +kernel
def t81809 : CertTree := (.branch false t120328 [(2,t120329),(4,t120330),(5,t120331)])
theorem t81809_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,2,7,5,6] [] [] t81809 = true := by
  dsimp only [t81809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120328_ok,t120329_ok,t120330_ok,t120331_ok]
  decide +kernel
def t81808 : CertTree := (.branch false t120324 [(2,t120325),(3,t120326),(7,t120327)])
theorem t81808_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,2,0,5,6] [] [] t81808 = true := by
  dsimp only [t81808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120324_ok,t120325_ok,t120326_ok,t120327_ok]
  decide +kernel
def t81807 : CertTree := (.branch false t120320 [(2,t120321),(4,t120322),(7,t120323)])
theorem t81807_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,2,0,5,6] [] [] t81807 = true := by
  dsimp only [t81807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120320_ok,t120321_ok,t120322_ok,t120323_ok]
  decide +kernel
def t81806 : CertTree := (.conflictDup 5 7 8 10)
theorem t81806_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,2,8,5,6] [] [] t81806 = true := by
  decide +kernel
def t81805 : CertTree := (.advance 6 8 t120319)
theorem t81805_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,2,8,5,6] [] [] t81805 = true := by
  dsimp only [t81805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120319_ok]
  decide +kernel
def t81804 : CertTree := (.conflictDup 0 3 7 9)
theorem t81804_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,2,8,5,6] [] [] t81804 = true := by
  decide +kernel
def t81803 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81803_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,2,8,5,6] [9] [] t81803 = true := by
  decide +kernel
def t81802 : CertTree := (.conflictDup 6 8 8 10)
theorem t81802_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,2,9,5,6] [] [] t81802 = true := by
  decide +kernel
def t81801 : CertTree := (.advance 5 7 t120318)
theorem t81801_ok : checkTreeNode 11 72 10 [1,3,0,9,7,8,2,0,5,6] [] [] t81801 = true := by
  dsimp only [t81801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120318_ok]
  decide +kernel
def t81800 : CertTree := (.advance 5 7 t120317)
theorem t81800_ok : checkTreeNode 11 72 10 [1,3,9,0,7,8,2,0,5,6] [] [] t81800 = true := by
  dsimp only [t81800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120317_ok]
  decide +kernel
def t81799 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t81799_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,2,0,5,6] [9] [] t81799 = true := by
  decide +kernel
def t81798 : CertTree := (.conflictDup 6 8 8 10)
theorem t81798_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,2,9,5,6] [] [] t81798 = true := by
  decide +kernel
def t81797 : CertTree := (.conflictDup 5 7 8 10)
theorem t81797_ok : checkTreeNode 11 72 10 [1,3,0,8,7,9,2,0,5,6] [] [] t81797 = true := by
  decide +kernel
def t81796 : CertTree := (.branch false t120314 [(5,t120315),(7,t120316)])
theorem t81796_ok : checkTreeNode 11 72 10 [1,3,9,8,7,0,2,0,5,6] [] [] t81796 = true := by
  dsimp only [t81796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120314_ok,t120315_ok,t120316_ok]
  decide +kernel
def t81795 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81795_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,2,0,5,6] [9] [] t81795 = true := by
  decide +kernel
def t81794 : CertTree := (.conflictDup 5 7 8 10)
theorem t81794_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,2,8,5,6] [] [] t81794 = true := by
  decide +kernel
def t81793 : CertTree := (.advance 6 8 t120313)
theorem t81793_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,2,8,5,6] [] [] t81793 = true := by
  dsimp only [t81793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120313_ok]
  decide +kernel
def t81792 : CertTree := (.conflictDup 1 4 7 10)
theorem t81792_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,2,8,5,6] [] [] t81792 = true := by
  decide +kernel
def t81791 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81791_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,2,8,5,6] [9] [] t81791 = true := by
  decide +kernel
def t81790 : CertTree := (.conflictDup 6 8 8 10)
theorem t81790_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,2,9,5,6] [] [] t81790 = true := by
  decide +kernel
def t81789 : CertTree := (.advance 5 7 t120312)
theorem t81789_ok : checkTreeNode 11 72 10 [1,3,0,7,9,8,2,0,5,6] [] [] t81789 = true := by
  dsimp only [t81789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120312_ok]
  decide +kernel
def t81788 : CertTree := (.advance 5 7 t120311)
theorem t81788_ok : checkTreeNode 11 72 10 [1,3,9,7,0,8,2,0,5,6] [] [] t81788 = true := by
  dsimp only [t81788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120311_ok]
  decide +kernel
def t81787 : CertTree := (.dual 10 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x9420314a1c318818c2),(1,p 0x529418c6),(2,p 0x294a)] [])
theorem t81787_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,2,0,5,6] [9] [] t81787 = true := by
  decide +kernel
def t81786 : CertTree := (.conflictDup 6 8 8 10)
theorem t81786_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,2,9,5,6] [] [] t81786 = true := by
  decide +kernel
def t81785 : CertTree := (.conflictDup 5 7 8 10)
theorem t81785_ok : checkTreeNode 11 72 10 [1,3,0,7,8,9,2,0,5,6] [] [] t81785 = true := by
  decide +kernel
def t81784 : CertTree := (.branch false t120308 [(5,t120309),(7,t120310)])
theorem t81784_ok : checkTreeNode 11 72 10 [1,3,9,7,8,0,2,0,5,6] [] [] t81784 = true := by
  dsimp only [t81784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120308_ok,t120309_ok,t120310_ok]
  decide +kernel
def t81783 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81783_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,2,0,5,6] [9] [] t81783 = true := by
  decide +kernel
def t81782 : CertTree := (.dual 4 [(1,p 0x34b1c318818c2),(1,p 0x59218c6)] [])
theorem t81782_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,2,9,5,7] [] [] t81782 = true := by
  decide +kernel
def t81781 : CertTree := (.branch false t120304 [(2,t120305),(3,t120306),(7,t120307)])
theorem t81781_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,2,0,5,7] [] [] t81781 = true := by
  dsimp only [t81781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120304_ok,t120305_ok,t120306_ok,t120307_ok]
  decide +kernel
def t81780 : CertTree := (.branch false t120300 [(2,t120301),(4,t120302),(7,t120303)])
theorem t81780_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,2,0,5,7] [] [] t81780 = true := by
  dsimp only [t81780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120300_ok,t120301_ok,t120302_ok,t120303_ok]
  decide +kernel
def t81779 : CertTree := (.conflictDup 1 3 8 10)
theorem t81779_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,2,0,5,7] [] [] t81779 = true := by
  decide +kernel
def t81778 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t81778_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,2,0,5,7] [9] [] t81778 = true := by
  decide +kernel
def t81777 : CertTree := (.branch false t120296 [(2,t120297),(3,t120298),(7,t120299)])
theorem t81777_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,0,5,9] [] [] t81777 = true := by
  dsimp only [t81777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120296_ok,t120297_ok,t120298_ok,t120299_ok]
  decide +kernel
def t81776 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t81776_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,9,5,0] [] [] t81776 = true := by
  decide +kernel
def t81775 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t81775_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,2,0,5,0] [] [] t81775 = true := by
  decide +kernel
def t81774 : CertTree := (.conflictDup 0 3 4 6)
theorem t81774_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,2,0,5,0] [] [] t81774 = true := by
  decide +kernel
def t81773 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t81773_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,0,5,0] [9] [] t81773 = true := by
  decide +kernel
def t81772 : CertTree := (.branch false t120292 [(2,t120293),(4,t120294),(7,t120295)])
theorem t81772_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,0,5,9] [] [] t81772 = true := by
  dsimp only [t81772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120292_ok,t120293_ok,t120294_ok,t120295_ok]
  decide +kernel
def t81771 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t81771_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,9,5,0] [] [] t81771 = true := by
  decide +kernel
def t81770 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c2c518820c2),(666,p 0x2a529254a41c420c2c418820c2),(4667,p 0x5294)] [])
theorem t81770_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,2,0,5,0] [] [] t81770 = true := by
  decide +kernel
def t81769 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t81769_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,2,0,5,0] [] [] t81769 = true := by
  decide +kernel
def t81768 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t81768_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,0,5,0] [9] [] t81768 = true := by
  decide +kernel
def t47936 : CertTree := (.conflictDup 0 3 6 8)
theorem t47936_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,2,8,7,5] [] [] t47936 = true := by
  decide +kernel
def t47935 : CertTree := (.conflictDup 0 3 5 7)
theorem t47935_ok : checkTreeNode 11 72 9 [1,3,6,0,0,8,2,0,7,5] [] [] t47935 = true := by
  decide +kernel
def t47934 : CertTree := (.advance 1 3 t81811)
theorem t47934_ok : checkTreeNode 11 72 9 [1,3,6,0,8,0,2,0,7,5] [] [] t47934 = true := by
  dsimp only [t47934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81811_ok]
  decide +kernel
def t47933 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t47933_ok : checkTreeNode 11 72 9 [1,3,6,8,0,0,2,0,7,5] [] [] t47933 = true := by
  decide +kernel
def t47932 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t47932_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,2,0,7,5] [8] [] t47932 = true := by
  decide +kernel
def t47931 : CertTree := (.advance 1 3 t81810)
theorem t47931_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,0,8,5] [] [] t47931 = true := by
  dsimp only [t47931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81810_ok]
  decide +kernel
def t47930 : CertTree := (.conflictDup 0 3 6 8)
theorem t47930_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,8,0,5] [] [] t47930 = true := by
  decide +kernel
def t47929 : CertTree := (.conflictDup 0 3 5 7)
theorem t47929_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,2,0,0,5] [] [] t47929 = true := by
  decide +kernel
def t47928 : CertTree := (.dual 16 [(2,p 0x555290722398a),(1,p 0x55121071e398a),(1,p 0xa4a4398c)] [])
theorem t47928_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,2,0,0,5] [] [] t47928 = true := by
  decide +kernel
def t47927 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t47927_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,0,0,5] [8] [] t47927 = true := by
  decide +kernel
def t47926 : CertTree := (.dual 4 [(1,p 0x34b24318818c2),(1,p 0x162108)] [])
theorem t47926_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,2,7,5,6] [] [] t47926 = true := by
  decide +kernel
def t47925 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47925_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,2,7,5,6] [] [] t47925 = true := by
  decide +kernel
def t47924 : CertTree := (.advance 6 8 t81809)
theorem t47924_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,2,7,5,6] [] [] t47924 = true := by
  dsimp only [t47924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81809_ok]
  decide +kernel
def t47923 : CertTree := (.conflictDup 1 3 8 10)
theorem t47923_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,2,7,5,6] [] [] t47923 = true := by
  decide +kernel
def t47922 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t47922_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,2,7,5,6] [8] [] t47922 = true := by
  decide +kernel
def t47921 : CertTree := (.dual 4 [(1,p 0x34b24318818c2),(1,p 0x162108)] [])
theorem t47921_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,2,8,5,6] [] [] t47921 = true := by
  decide +kernel
def t47920 : CertTree := (.advance 5 7 t81808)
theorem t47920_ok : checkTreeNode 11 72 9 [1,3,0,0,8,7,2,0,5,6] [] [] t47920 = true := by
  dsimp only [t47920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81808_ok]
  decide +kernel
def t47919 : CertTree := (.advance 5 7 t81807)
theorem t47919_ok : checkTreeNode 11 72 9 [1,3,0,8,0,7,2,0,5,6] [] [] t47919 = true := by
  dsimp only [t47919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81807_ok]
  decide +kernel
def t47918 : CertTree := (.conflictDup 1 3 8 10)
theorem t47918_ok : checkTreeNode 11 72 9 [1,3,8,0,0,7,2,0,5,6] [] [] t47918 = true := by
  decide +kernel
def t47917 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t47917_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,2,0,5,6] [8] [] t47917 = true := by
  decide +kernel
def t47916 : CertTree := (.branch false t81803 [(2,t81804),(3,t81805),(5,t81806)])
theorem t47916_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,2,8,5,6] [] [] t47916 = true := by
  dsimp only [t47916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81803_ok,t81804_ok,t81805_ok,t81806_ok]
  decide +kernel
def t47915 : CertTree := (.branch false t81799 [(2,t81800),(3,t81801),(7,t81802)])
theorem t47915_ok : checkTreeNode 11 72 9 [1,3,0,0,7,8,2,0,5,6] [] [] t47915 = true := by
  dsimp only [t47915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81799_ok,t81800_ok,t81801_ok,t81802_ok]
  decide +kernel
def t47914 : CertTree := (.branch false t81795 [(2,t81796),(5,t81797),(7,t81798)])
theorem t47914_ok : checkTreeNode 11 72 9 [1,3,0,8,7,0,2,0,5,6] [] [] t47914 = true := by
  dsimp only [t47914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81795_ok,t81796_ok,t81797_ok,t81798_ok]
  decide +kernel
def t47913 : CertTree := (.conflictDup 1 3 8 10)
theorem t47913_ok : checkTreeNode 11 72 9 [1,3,8,0,7,0,2,0,5,6] [] [] t47913 = true := by
  decide +kernel
def t47912 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47912_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,2,0,5,6] [8] [] t47912 = true := by
  decide +kernel
def t47911 : CertTree := (.branch false t81791 [(2,t81792),(4,t81793),(5,t81794)])
theorem t47911_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,2,8,5,6] [] [] t47911 = true := by
  dsimp only [t47911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81791_ok,t81792_ok,t81793_ok,t81794_ok]
  decide +kernel
def t47910 : CertTree := (.branch false t81787 [(2,t81788),(4,t81789),(7,t81790)])
theorem t47910_ok : checkTreeNode 11 72 9 [1,3,0,7,0,8,2,0,5,6] [] [] t47910 = true := by
  dsimp only [t47910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81787_ok,t81788_ok,t81789_ok,t81790_ok]
  decide +kernel
def t47909 : CertTree := (.branch false t81783 [(2,t81784),(5,t81785),(7,t81786)])
theorem t47909_ok : checkTreeNode 11 72 9 [1,3,0,7,8,0,2,0,5,6] [] [] t47909 = true := by
  dsimp only [t47909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81783_ok,t81784_ok,t81785_ok,t81786_ok]
  decide +kernel
def t47908 : CertTree := (.conflictDup 1 3 8 10)
theorem t47908_ok : checkTreeNode 11 72 9 [1,3,8,7,0,0,2,0,5,6] [] [] t47908 = true := by
  decide +kernel
def t47907 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47907_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,2,0,5,6] [8] [] t47907 = true := by
  decide +kernel
def t47906 : CertTree := (.branch false t81778 [(2,t81779),(3,t81780),(4,t81781),(7,t81782)])
theorem t47906_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,2,0,5,7] [] [] t47906 = true := by
  dsimp only [t47906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81778_ok,t81779_ok,t81780_ok,t81781_ok,t81782_ok]
  decide +kernel
def t47905 : CertTree := (.branch false t81773 [(2,t81774),(3,t81775),(7,t81776),(9,t81777)])
theorem t47905_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,2,0,5,0] [] [] t47905 = true := by
  dsimp only [t47905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81773_ok,t81774_ok,t81775_ok,t81776_ok,t81777_ok]
  decide +kernel
def t47904 : CertTree := (.branch false t81768 [(2,t81769),(4,t81770),(7,t81771),(9,t81772)])
theorem t47904_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,2,0,5,0] [] [] t47904 = true := by
  dsimp only [t47904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81768_ok,t81769_ok,t81770_ok,t81771_ok,t81772_ok]
  decide +kernel
def t24107 : CertTree := (.branch false t47932 [(3,t47933),(4,t47934),(5,t47935),(7,t47936)])
theorem t24107_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,0,7,5] [] [] t24107 = true := by
  dsimp only [t24107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47932_ok,t47933_ok,t47934_ok,t47935_ok,t47936_ok]
  decide +kernel
def t24106 : CertTree := (.conflictDup 1 3 6 8)
theorem t24106_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,7,0,5] [] [] t24106 = true := by
  decide +kernel
def t24105 : CertTree := (.conflictDup 1 3 5 7)
theorem t24105_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,2,0,0,5] [] [] t24105 = true := by
  decide +kernel
def t24104 : CertTree := (.branch false t47927 [(3,t47928),(5,t47929),(7,t47930),(8,t47931)])
theorem t24104_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,2,0,0,5] [] [] t24104 = true := by
  dsimp only [t24104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47927_ok,t47928_ok,t47929_ok,t47930_ok,t47931_ok]
  decide +kernel
def t24103 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24103_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,2,0,0,5] [] [] t24103 = true := by
  decide +kernel
def t24102 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t24102_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,0,0,5] [7] [] t24102 = true := by
  decide +kernel
def t24101 : CertTree := (.branch false t47922 [(2,t47923),(3,t47924),(4,t47925),(5,t47926)])
theorem t24101_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,7,5,6] [] [] t24101 = true := by
  dsimp only [t24101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47922_ok,t47923_ok,t47924_ok,t47925_ok,t47926_ok]
  decide +kernel
def t24100 : CertTree := (.branch false t47917 [(2,t47918),(3,t47919),(4,t47920),(7,t47921)])
theorem t24100_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,2,0,5,6] [] [] t24100 = true := by
  dsimp only [t24100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47917_ok,t47918_ok,t47919_ok,t47920_ok,t47921_ok]
  decide +kernel
def t24099 : CertTree := (.branch false t47912 [(2,t47913),(3,t47914),(5,t47915),(7,t47916)])
theorem t24099_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,2,0,5,6] [] [] t24099 = true := by
  dsimp only [t24099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47912_ok,t47913_ok,t47914_ok,t47915_ok,t47916_ok]
  decide +kernel
def t24098 : CertTree := (.branch false t47907 [(2,t47908),(4,t47909),(5,t47910),(7,t47911)])
theorem t24098_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,2,0,5,6] [] [] t24098 = true := by
  dsimp only [t24098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47907_ok,t47908_ok,t47909_ok,t47910_ok,t47911_ok]
  decide +kernel
def t24097 : CertTree := (.conflictDup 0 3 8 10)
theorem t24097_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,2,0,5,6] [] [] t24097 = true := by
  decide +kernel
def t24096 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24096_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,0,5,6] [7] [] t24096 = true := by
  decide +kernel
def t24095 : CertTree := (.advance 5 7 t47906)
theorem t24095_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,0,5,7] [] [] t24095 = true := by
  dsimp only [t24095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47906_ok]
  decide +kernel
def t24094 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t24094_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,7,5,0] [] [] t24094 = true := by
  decide +kernel
def t24093 : CertTree := (.advance 5 7 t47905)
theorem t24093_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,2,0,5,0] [] [] t24093 = true := by
  dsimp only [t24093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47905_ok]
  decide +kernel
def t24092 : CertTree := (.advance 5 7 t47904)
theorem t24092_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,2,0,5,0] [] [] t24092 = true := by
  dsimp only [t24092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47904_ok]
  decide +kernel
def t24091 : CertTree := (.dual 9999 [(263,p 0x1529492a520e29062278c41852082902),(614,p 0x1529492a4a0e25061e58841842082102),(614,p 0x54a52499283884187922106),(2807,p 0x152949162108)] [])
theorem t24091_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,2,0,5,0] [] [] t24091 = true := by
  decide +kernel
def t24090 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t24090_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,0,5,0] [7] [] t24090 = true := by
  decide +kernel
def t9511 : CertTree := (.branch false t24102 [(3,t24103),(4,t24104),(5,t24105),(7,t24106),(8,t24107)])
theorem t9511_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,2,0,0,5] [] [] t9511 = true := by
  dsimp only [t9511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24102_ok,t24103_ok,t24104_ok,t24105_ok,t24106_ok,t24107_ok]
  decide +kernel
def t9510 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t9510_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,0,0,5] [6] [] t9510 = true := by
  decide +kernel
def t9509 : CertTree := (.branch false t24096 [(2,t24097),(3,t24098),(4,t24099),(5,t24100),(7,t24101)])
theorem t9509_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,0,5,6] [] [] t9509 = true := by
  dsimp only [t9509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24096_ok,t24097_ok,t24098_ok,t24099_ok,t24100_ok,t24101_ok]
  decide +kernel
def t9508 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t9508_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,6,5,0] [] [] t9508 = true := by
  decide +kernel
def t9507 : CertTree := (.branch false t24090 [(2,t24091),(3,t24092),(4,t24093),(7,t24094),(9,t24095)])
theorem t9507_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,2,0,5,0] [] [] t9507 = true := by
  dsimp only [t9507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24090_ok,t24091_ok,t24092_ok,t24093_ok,t24094_ok,t24095_ok]
  decide +kernel
end Pure11L72
