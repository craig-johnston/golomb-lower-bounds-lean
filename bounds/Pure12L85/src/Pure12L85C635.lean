import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198618 : CertTree := (.conflictDup 4 6 7 9)
theorem t198618_ok : checkTreeNode 12 85 14 [2,1,0,10,9,8,6,13,4,7,5] [] [] t198618 = true := by
  decide +kernel
def t198617 : CertTree := (.conflictDup 0 3 8 11)
theorem t198617_ok : checkTreeNode 12 85 14 [2,1,13,10,9,8,6,0,4,7,5] [] [] t198617 = true := by
  decide +kernel
def t198616 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198616_ok : checkTreeNode 12 85 14 [2,1,0,10,9,8,6,0,4,7,5] [13] [] t198616 = true := by
  decide +kernel
def t198615 : CertTree := (.conflictDup 4 7 7 10)
theorem t198615_ok : checkTreeNode 12 85 14 [2,1,0,9,10,8,6,13,4,7,5] [] [] t198615 = true := by
  decide +kernel
def t198614 : CertTree := (.conflictDup 0 3 8 11)
theorem t198614_ok : checkTreeNode 12 85 14 [2,1,13,9,10,8,6,0,4,7,5] [] [] t198614 = true := by
  decide +kernel
def t198613 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198613_ok : checkTreeNode 12 85 14 [2,1,0,9,10,8,6,0,4,7,5] [13] [] t198613 = true := by
  decide +kernel
def t198612 : CertTree := (.conflictDup 4 6 7 9)
theorem t198612_ok : checkTreeNode 12 85 14 [2,1,0,10,8,9,6,13,4,7,5] [] [] t198612 = true := by
  decide +kernel
def t198611 : CertTree := (.conflictDup 0 3 8 11)
theorem t198611_ok : checkTreeNode 12 85 14 [2,1,13,10,8,9,6,0,4,7,5] [] [] t198611 = true := by
  decide +kernel
def t198610 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198610_ok : checkTreeNode 12 85 14 [2,1,0,10,8,9,6,0,4,7,5] [13] [] t198610 = true := by
  decide +kernel
def t198609 : CertTree := (.conflictDup 4 6 6 8)
theorem t198609_ok : checkTreeNode 12 85 14 [2,1,0,8,10,9,6,13,4,7,5] [] [] t198609 = true := by
  decide +kernel
def t198608 : CertTree := (.conflictDup 0 3 8 11)
theorem t198608_ok : checkTreeNode 12 85 14 [2,1,13,8,10,9,6,0,4,7,5] [] [] t198608 = true := by
  decide +kernel
def t198607 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198607_ok : checkTreeNode 12 85 14 [2,1,0,8,10,9,6,0,4,7,5] [13] [] t198607 = true := by
  decide +kernel
def t179648 : CertTree := (.branch false t198616 [(2,t198617),(7,t198618)])
theorem t179648_ok : checkTreeNode 12 85 13 [2,1,0,10,9,8,6,0,4,7,5] [] [] t179648 = true := by
  dsimp only [t179648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198616_ok,t198617_ok,t198618_ok]
  decide +kernel
def t179647 : CertTree := (.branch false t198613 [(2,t198614),(7,t198615)])
theorem t179647_ok : checkTreeNode 12 85 13 [2,1,0,9,10,8,6,0,4,7,5] [] [] t179647 = true := by
  dsimp only [t179647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198613_ok,t198614_ok,t198615_ok]
  decide +kernel
def t179646 : CertTree := (.branch false t198610 [(2,t198611),(7,t198612)])
theorem t179646_ok : checkTreeNode 12 85 13 [2,1,0,10,8,9,6,0,4,7,5] [] [] t179646 = true := by
  dsimp only [t179646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198610_ok,t198611_ok,t198612_ok]
  decide +kernel
def t179645 : CertTree := (.branch false t198607 [(2,t198608),(7,t198609)])
theorem t179645_ok : checkTreeNode 12 85 13 [2,1,0,8,10,9,6,0,4,7,5] [] [] t179645 = true := by
  dsimp only [t179645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198607_ok,t198608_ok,t198609_ok]
  decide +kernel
def t147286 : CertTree := (.advance 9 11 t179648)
theorem t147286_ok : checkTreeNode 12 85 12 [2,1,0,10,9,8,6,0,4,7,5] [] [] t147286 = true := by
  dsimp only [t147286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179648_ok]
  decide +kernel
def t147285 : CertTree := (.advance 9 11 t179647)
theorem t147285_ok : checkTreeNode 12 85 12 [2,1,0,9,10,8,6,0,4,7,5] [] [] t147285 = true := by
  dsimp only [t147285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179647_ok]
  decide +kernel
def t147284 : CertTree := (.advance 9 11 t179646)
theorem t147284_ok : checkTreeNode 12 85 12 [2,1,0,10,8,9,6,0,4,7,5] [] [] t147284 = true := by
  dsimp only [t147284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179646_ok]
  decide +kernel
def t147283 : CertTree := (.advance 9 11 t179645)
theorem t147283_ok : checkTreeNode 12 85 12 [2,1,0,8,10,9,6,0,4,7,5] [] [] t147283 = true := by
  dsimp only [t147283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179645_ok]
  decide +kernel
def t147282 : CertTree := (.conflictDup 7 9 9 11)
theorem t147282_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,6,11,4,10,5] [] [] t147282 = true := by
  decide +kernel
def t147281 : CertTree := (.conflictDup 2 4 8 11)
theorem t147281_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,6,0,4,10,5] [] [] t147281 = true := by
  decide +kernel
def t147280 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t147280_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,6,0,4,10,5] [11] [] t147280 = true := by
  decide +kernel
def t108074 : CertTree := (.conflictDup 6 8 8 11)
theorem t108074_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,6,10,4,7,5] [] [] t108074 = true := by
  decide +kernel
def t108073 : CertTree := (.advance 8 10 t147286)
theorem t108073_ok : checkTreeNode 12 85 11 [2,1,0,10,9,8,6,0,4,7,5] [] [] t108073 = true := by
  dsimp only [t108073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147286_ok]
  decide +kernel
def t108072 : CertTree := (.conflictDup 1 3 8 10)
theorem t108072_ok : checkTreeNode 12 85 11 [2,1,10,0,9,8,6,0,4,7,5] [] [] t108072 = true := by
  decide +kernel
def t108071 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108071_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,6,0,4,7,5] [10] [] t108071 = true := by
  decide +kernel
def t108070 : CertTree := (.conflictDup 6 8 8 11)
theorem t108070_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,6,10,4,7,5] [] [] t108070 = true := by
  decide +kernel
def t108069 : CertTree := (.advance 8 10 t147285)
theorem t108069_ok : checkTreeNode 12 85 11 [2,1,0,9,10,8,6,0,4,7,5] [] [] t108069 = true := by
  dsimp only [t108069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147285_ok]
  decide +kernel
def t108068 : CertTree := (.conflictDup 1 3 8 10)
theorem t108068_ok : checkTreeNode 12 85 11 [2,1,10,9,0,8,6,0,4,7,5] [] [] t108068 = true := by
  decide +kernel
def t108067 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108067_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,6,0,4,7,5] [10] [] t108067 = true := by
  decide +kernel
def t108066 : CertTree := (.conflictDup 6 8 8 11)
theorem t108066_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,6,10,4,7,5] [] [] t108066 = true := by
  decide +kernel
def t108065 : CertTree := (.advance 8 10 t147284)
theorem t108065_ok : checkTreeNode 12 85 11 [2,1,0,10,8,9,6,0,4,7,5] [] [] t108065 = true := by
  dsimp only [t108065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147284_ok]
  decide +kernel
def t108064 : CertTree := (.conflictDup 1 3 8 10)
theorem t108064_ok : checkTreeNode 12 85 11 [2,1,10,0,8,9,6,0,4,7,5] [] [] t108064 = true := by
  decide +kernel
def t108063 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108063_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,6,0,4,7,5] [10] [] t108063 = true := by
  decide +kernel
def t108062 : CertTree := (.conflictDup 6 8 8 11)
theorem t108062_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,6,10,4,7,5] [] [] t108062 = true := by
  decide +kernel
def t108061 : CertTree := (.conflictDup 5 7 8 11)
theorem t108061_ok : checkTreeNode 12 85 11 [2,1,0,9,8,10,6,0,4,7,5] [] [] t108061 = true := by
  decide +kernel
def t108060 : CertTree := (.conflictDup 1 3 8 10)
theorem t108060_ok : checkTreeNode 12 85 11 [2,1,10,9,8,0,6,0,4,7,5] [] [] t108060 = true := by
  decide +kernel
def t108059 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108059_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,6,0,4,7,5] [10] [] t108059 = true := by
  decide +kernel
def t108058 : CertTree := (.conflictDup 6 8 8 11)
theorem t108058_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,6,10,4,7,5] [] [] t108058 = true := by
  decide +kernel
def t108057 : CertTree := (.advance 8 10 t147283)
theorem t108057_ok : checkTreeNode 12 85 11 [2,1,0,8,10,9,6,0,4,7,5] [] [] t108057 = true := by
  dsimp only [t108057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147283_ok]
  decide +kernel
def t108056 : CertTree := (.conflictDup 1 3 8 10)
theorem t108056_ok : checkTreeNode 12 85 11 [2,1,10,8,0,9,6,0,4,7,5] [] [] t108056 = true := by
  decide +kernel
def t108055 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108055_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,6,0,4,7,5] [10] [] t108055 = true := by
  decide +kernel
def t108054 : CertTree := (.conflictDup 6 8 8 11)
theorem t108054_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,6,10,4,7,5] [] [] t108054 = true := by
  decide +kernel
def t108053 : CertTree := (.conflictDup 5 7 8 11)
theorem t108053_ok : checkTreeNode 12 85 11 [2,1,0,8,9,10,6,0,4,7,5] [] [] t108053 = true := by
  decide +kernel
def t108052 : CertTree := (.conflictDup 1 3 8 10)
theorem t108052_ok : checkTreeNode 12 85 11 [2,1,10,8,9,0,6,0,4,7,5] [] [] t108052 = true := by
  decide +kernel
def t108051 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108051_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,6,0,4,7,5] [10] [] t108051 = true := by
  decide +kernel
def t108050 : CertTree := (.conflictDup 4 6 9 11)
theorem t108050_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,0,4,10,5] [] [] t108050 = true := by
  decide +kernel
def t108049 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t108049_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,10,4,0,5] [] [] t108049 = true := by
  decide +kernel
def t108048 : CertTree := (.conflictDup 0 3 5 7)
theorem t108048_ok : checkTreeNode 12 85 11 [2,1,10,9,8,7,6,0,4,0,5] [] [] t108048 = true := by
  decide +kernel
def t108047 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108047_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,0,4,0,5] [10] [] t108047 = true := by
  decide +kernel
def t108046 : CertTree := (.branch false t147280 [(2,t147281),(7,t147282)])
theorem t108046_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,0,4,10,5] [] [] t108046 = true := by
  dsimp only [t108046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147280_ok,t147281_ok,t147282_ok]
  decide +kernel
def t108045 : CertTree := (.conflictDup 4 6 6 8)
theorem t108045_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,10,4,0,5] [] [] t108045 = true := by
  decide +kernel
def t108044 : CertTree := (.conflictDup 0 3 5 7)
theorem t108044_ok : checkTreeNode 12 85 11 [2,1,10,8,9,7,6,0,4,0,5] [] [] t108044 = true := by
  decide +kernel
def t108043 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108043_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,0,4,0,5] [10] [] t108043 = true := by
  decide +kernel
def t108042 : CertTree := (.conflictDup 4 7 7 10)
theorem t108042_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,10,4,8,5] [] [] t108042 = true := by
  decide +kernel
def t108041 : CertTree := (.conflictDup 3 5 8 11)
theorem t108041_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,6,0,4,8,5] [] [] t108041 = true := by
  decide +kernel
def t108040 : CertTree := (.conflictDup 0 3 9 11)
theorem t108040_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,6,0,4,8,5] [] [] t108040 = true := by
  decide +kernel
def t108039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108039_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,0,4,8,5] [10] [] t108039 = true := by
  decide +kernel
def t108038 : CertTree := (.conflictDup 3 5 6 8)
theorem t108038_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,6,10,4,8,5] [] [] t108038 = true := by
  decide +kernel
def t108037 : CertTree := (.conflictDup 4 6 8 11)
theorem t108037_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,6,0,4,8,5] [] [] t108037 = true := by
  decide +kernel
def t108036 : CertTree := (.conflictDup 0 3 9 11)
theorem t108036_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,6,0,4,8,5] [] [] t108036 = true := by
  decide +kernel
def t108035 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108035_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,6,0,4,8,5] [10] [] t108035 = true := by
  decide +kernel
def t108034 : CertTree := (.conflictDup 4 6 9 11)
theorem t108034_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,0,4,10,5] [] [] t108034 = true := by
  decide +kernel
def t108033 : CertTree := (.conflictDup 5 7 7 9)
theorem t108033_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,10,4,0,5] [] [] t108033 = true := by
  decide +kernel
def t108032 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t108032_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,6,0,4,0,5] [] [] t108032 = true := by
  decide +kernel
def t108031 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108031_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,0,4,0,5] [10] [] t108031 = true := by
  decide +kernel
def t108030 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t108030_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,10,4,8,5] [] [] t108030 = true := by
  decide +kernel
def t108029 : CertTree := (.conflictDup 3 5 8 11)
theorem t108029_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,6,0,4,8,5] [] [] t108029 = true := by
  decide +kernel
def t108028 : CertTree := (.conflictDup 0 3 9 11)
theorem t108028_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,6,0,4,8,5] [] [] t108028 = true := by
  decide +kernel
def t108027 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108027_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,0,4,8,5] [10] [] t108027 = true := by
  decide +kernel
def t108026 : CertTree := (.conflictDup 3 5 6 8)
theorem t108026_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,6,10,4,8,5] [] [] t108026 = true := by
  decide +kernel
def t108025 : CertTree := (.conflictDup 3 5 5 7)
theorem t108025_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,6,0,4,8,5] [] [] t108025 = true := by
  decide +kernel
def t108024 : CertTree := (.conflictDup 0 3 9 11)
theorem t108024_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,6,0,4,8,5] [] [] t108024 = true := by
  decide +kernel
def t108023 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108023_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,6,0,4,8,5] [10] [] t108023 = true := by
  decide +kernel
def t70090 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t70090_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,9,4,7,5] [] [] t70090 = true := by
  decide +kernel
def t70089 : CertTree := (.branch false t108071 [(2,t108072),(3,t108073),(7,t108074)])
theorem t70089_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,6,0,4,7,5] [] [] t70089 = true := by
  dsimp only [t70089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108071_ok,t108072_ok,t108073_ok,t108074_ok]
  decide +kernel
def t70088 : CertTree := (.branch false t108067 [(2,t108068),(4,t108069),(7,t108070)])
theorem t70088_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,6,0,4,7,5] [] [] t70088 = true := by
  dsimp only [t70088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108067_ok,t108068_ok,t108069_ok,t108070_ok]
  decide +kernel
def t70087 : CertTree := (.conflictDup 0 3 9 11)
theorem t70087_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,6,0,4,7,5] [] [] t70087 = true := by
  decide +kernel
def t70086 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t70086_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,0,4,7,5] [9] [] t70086 = true := by
  decide +kernel
def t70085 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70085_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,9,4,7,5] [] [] t70085 = true := by
  decide +kernel
def t70084 : CertTree := (.branch false t108063 [(2,t108064),(3,t108065),(7,t108066)])
theorem t70084_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,6,0,4,7,5] [] [] t70084 = true := by
  dsimp only [t70084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108063_ok,t108064_ok,t108065_ok,t108066_ok]
  decide +kernel
def t70083 : CertTree := (.branch false t108059 [(2,t108060),(5,t108061),(7,t108062)])
theorem t70083_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,6,0,4,7,5] [] [] t70083 = true := by
  dsimp only [t70083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108059_ok,t108060_ok,t108061_ok,t108062_ok]
  decide +kernel
def t70082 : CertTree := (.conflictDup 0 3 9 11)
theorem t70082_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,6,0,4,7,5] [] [] t70082 = true := by
  decide +kernel
def t70081 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70081_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,0,4,7,5] [9] [] t70081 = true := by
  decide +kernel
def t70080 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70080_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,9,4,7,5] [] [] t70080 = true := by
  decide +kernel
def t70079 : CertTree := (.branch false t108055 [(2,t108056),(4,t108057),(7,t108058)])
theorem t70079_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,6,0,4,7,5] [] [] t70079 = true := by
  dsimp only [t70079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108055_ok,t108056_ok,t108057_ok,t108058_ok]
  decide +kernel
def t70078 : CertTree := (.branch false t108051 [(2,t108052),(5,t108053),(7,t108054)])
theorem t70078_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,6,0,4,7,5] [] [] t70078 = true := by
  dsimp only [t70078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108051_ok,t108052_ok,t108053_ok,t108054_ok]
  decide +kernel
def t70077 : CertTree := (.conflictDup 0 3 9 11)
theorem t70077_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,6,0,4,7,5] [] [] t70077 = true := by
  decide +kernel
def t70076 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70076_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,0,4,7,5] [9] [] t70076 = true := by
  decide +kernel
def t70075 : CertTree := (.conflictDup 5 7 8 10)
theorem t70075_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,4,9,5] [] [] t70075 = true := by
  decide +kernel
def t70074 : CertTree := (.conflictDup 5 7 7 9)
theorem t70074_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,9,4,0,5] [] [] t70074 = true := by
  decide +kernel
def t70073 : CertTree := (.branch false t108047 [(2,t108048),(7,t108049),(9,t108050)])
theorem t70073_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,6,0,4,0,5] [] [] t70073 = true := by
  dsimp only [t70073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108047_ok,t108048_ok,t108049_ok,t108050_ok]
  decide +kernel
def t70072 : CertTree := (.dual 4 [(1,p 0x172d49264a0e2c420c2104)] [])
theorem t70072_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,6,0,4,0,5] [] [] t70072 = true := by
  decide +kernel
def t70071 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70071_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,4,0,5] [9] [] t70071 = true := by
  decide +kernel
def t70070 : CertTree := (.conflictDup 5 7 8 10)
theorem t70070_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,4,9,5] [] [] t70070 = true := by
  decide +kernel
def t70069 : CertTree := (.conflictDup 5 7 7 9)
theorem t70069_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,9,4,0,5] [] [] t70069 = true := by
  decide +kernel
def t70068 : CertTree := (.branch false t108043 [(2,t108044),(7,t108045),(9,t108046)])
theorem t70068_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,6,0,4,0,5] [] [] t70068 = true := by
  dsimp only [t70068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108043_ok,t108044_ok,t108045_ok,t108046_ok]
  decide +kernel
def t70067 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t70067_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,6,0,4,0,5] [] [] t70067 = true := by
  decide +kernel
def t70066 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70066_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,4,0,5] [9] [] t70066 = true := by
  decide +kernel
def t70065 : CertTree := (.conflictDup 7 9 9 11)
theorem t70065_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,9,4,8,5] [] [] t70065 = true := by
  decide +kernel
def t70064 : CertTree := (.branch false t108039 [(2,t108040),(3,t108041),(7,t108042)])
theorem t70064_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,6,0,4,8,5] [] [] t70064 = true := by
  dsimp only [t70064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108039_ok,t108040_ok,t108041_ok,t108042_ok]
  decide +kernel
def t70063 : CertTree := (.branch false t108035 [(2,t108036),(5,t108037),(7,t108038)])
theorem t70063_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,6,0,4,8,5] [] [] t70063 = true := by
  dsimp only [t70063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108035_ok,t108036_ok,t108037_ok,t108038_ok]
  decide +kernel
def t70062 : CertTree := (.conflictDup 0 3 8 10)
theorem t70062_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,6,0,4,8,5] [] [] t70062 = true := by
  decide +kernel
def t70061 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70061_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,0,4,8,5] [9] [] t70061 = true := by
  decide +kernel
def t70060 : CertTree := (.conflictDup 5 7 9 11)
theorem t70060_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,4,9,5] [] [] t70060 = true := by
  decide +kernel
def t70059 : CertTree := (.conflictDup 4 6 6 8)
theorem t70059_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,9,4,0,5] [] [] t70059 = true := by
  decide +kernel
def t70058 : CertTree := (.branch false t108031 [(2,t108032),(7,t108033),(9,t108034)])
theorem t70058_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,6,0,4,0,5] [] [] t70058 = true := by
  dsimp only [t70058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108031_ok,t108032_ok,t108033_ok,t108034_ok]
  decide +kernel
def t70057 : CertTree := (.dual 4 [(1,p 0x172d49264a0e2c420c2104)] [])
theorem t70057_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,6,0,4,0,5] [] [] t70057 = true := by
  decide +kernel
def t70056 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70056_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,4,0,5] [9] [] t70056 = true := by
  decide +kernel
def t70055 : CertTree := (.conflictDup 7 9 9 11)
theorem t70055_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,9,4,8,5] [] [] t70055 = true := by
  decide +kernel
def t70054 : CertTree := (.branch false t108027 [(2,t108028),(4,t108029),(7,t108030)])
theorem t70054_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,6,0,4,8,5] [] [] t70054 = true := by
  dsimp only [t70054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108027_ok,t108028_ok,t108029_ok,t108030_ok]
  decide +kernel
def t70053 : CertTree := (.branch false t108023 [(2,t108024),(5,t108025),(7,t108026)])
theorem t70053_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,6,0,4,8,5] [] [] t70053 = true := by
  dsimp only [t70053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108023_ok,t108024_ok,t108025_ok,t108026_ok]
  decide +kernel
def t70052 : CertTree := (.conflictDup 1 4 8 11)
theorem t70052_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,6,0,4,8,5] [] [] t70052 = true := by
  decide +kernel
def t70051 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70051_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,0,4,8,5] [9] [] t70051 = true := by
  decide +kernel
def t70050 : CertTree := (.conflictDup 5 7 9 11)
theorem t70050_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,4,9,5] [] [] t70050 = true := by
  decide +kernel
def t70049 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70049_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,9,4,0,5] [] [] t70049 = true := by
  decide +kernel
def t70048 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t70048_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,6,0,4,0,5] [] [] t70048 = true := by
  decide +kernel
def t70047 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t70047_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,6,0,4,0,5] [] [] t70047 = true := by
  decide +kernel
def t70046 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70046_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,4,0,5] [9] [] t70046 = true := by
  decide +kernel
def t37581 : CertTree := (.conflictDup 7 9 9 11)
theorem t37581_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,8,4,7,5] [] [] t37581 = true := by
  decide +kernel
def t37580 : CertTree := (.branch false t70086 [(2,t70087),(3,t70088),(4,t70089),(7,t70090)])
theorem t37580_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,0,4,7,5] [] [] t37580 = true := by
  dsimp only [t37580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70086_ok,t70087_ok,t70088_ok,t70089_ok,t70090_ok]
  decide +kernel
def t37579 : CertTree := (.branch false t70081 [(2,t70082),(3,t70083),(5,t70084),(7,t70085)])
theorem t37579_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,0,4,7,5] [] [] t37579 = true := by
  dsimp only [t37579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70081_ok,t70082_ok,t70083_ok,t70084_ok,t70085_ok]
  decide +kernel
def t37578 : CertTree := (.branch false t70076 [(2,t70077),(4,t70078),(5,t70079),(7,t70080)])
theorem t37578_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,0,4,7,5] [] [] t37578 = true := by
  dsimp only [t37578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70076_ok,t70077_ok,t70078_ok,t70079_ok,t70080_ok]
  decide +kernel
def t37577 : CertTree := (.conflictDup 0 3 8 10)
theorem t37577_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,0,4,7,5] [] [] t37577 = true := by
  decide +kernel
def t37576 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37576_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,0,4,7,5] [8] [] t37576 = true := by
  decide +kernel
def t37575 : CertTree := (.conflictDup 5 7 9 11)
theorem t37575_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,4,8,5] [] [] t37575 = true := by
  decide +kernel
def t37574 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37574_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,8,4,0,5] [] [] t37574 = true := by
  decide +kernel
def t37573 : CertTree := (.branch false t70071 [(2,t70072),(3,t70073),(7,t70074),(9,t70075)])
theorem t37573_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,6,0,4,0,5] [] [] t37573 = true := by
  dsimp only [t37573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70071_ok,t70072_ok,t70073_ok,t70074_ok,t70075_ok]
  decide +kernel
def t37572 : CertTree := (.branch false t70066 [(2,t70067),(4,t70068),(7,t70069),(9,t70070)])
theorem t37572_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,6,0,4,0,5] [] [] t37572 = true := by
  dsimp only [t37572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70066_ok,t70067_ok,t70068_ok,t70069_ok,t70070_ok]
  decide +kernel
def t37571 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t37571_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,6,0,4,0,5] [] [] t37571 = true := by
  decide +kernel
def t37570 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37570_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,4,0,5] [8] [] t37570 = true := by
  decide +kernel
def t37569 : CertTree := (.branch false t70061 [(2,t70062),(3,t70063),(5,t70064),(7,t70065)])
theorem t37569_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,4,8,5] [] [] t37569 = true := by
  dsimp only [t37569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70061_ok,t70062_ok,t70063_ok,t70064_ok,t70065_ok]
  decide +kernel
def t37568 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t37568_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,8,4,0,5] [] [] t37568 = true := by
  decide +kernel
def t37567 : CertTree := (.branch false t70056 [(2,t70057),(3,t70058),(7,t70059),(9,t70060)])
theorem t37567_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,6,0,4,0,5] [] [] t37567 = true := by
  dsimp only [t37567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70056_ok,t70057_ok,t70058_ok,t70059_ok,t70060_ok]
  decide +kernel
def t37566 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37566_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,6,0,4,0,5] [] [] t37566 = true := by
  decide +kernel
def t37565 : CertTree := (.dual 40 [(1,p 0x172d492e5a0e4c931468a41852082902),(6,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c63142108),(4,p 0xa528318c)] [])
theorem t37565_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,6,0,4,0,5] [] [] t37565 = true := by
  decide +kernel
def t37564 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37564_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,4,0,5] [8] [] t37564 = true := by
  decide +kernel
def t37563 : CertTree := (.branch false t70051 [(2,t70052),(4,t70053),(5,t70054),(7,t70055)])
theorem t37563_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,4,8,5] [] [] t37563 = true := by
  dsimp only [t37563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70051_ok,t70052_ok,t70053_ok,t70054_ok,t70055_ok]
  decide +kernel
def t37562 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t37562_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,8,4,0,5] [] [] t37562 = true := by
  decide +kernel
def t37561 : CertTree := (.branch false t70046 [(2,t70047),(4,t70048),(7,t70049),(9,t70050)])
theorem t37561_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,6,0,4,0,5] [] [] t37561 = true := by
  dsimp only [t37561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70046_ok,t70047_ok,t70048_ok,t70049_ok,t70050_ok]
  decide +kernel
def t37560 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37560_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,6,0,4,0,5] [] [] t37560 = true := by
  decide +kernel
def t37559 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t37559_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,6,0,4,0,5] [] [] t37559 = true := by
  decide +kernel
def t37558 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t37558_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,4,0,5] [8] [] t37558 = true := by
  decide +kernel
def t18902 : CertTree := (.branch false t37576 [(2,t37577),(3,t37578),(4,t37579),(5,t37580),(7,t37581)])
theorem t18902_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,4,7,5] [] [] t18902 = true := by
  dsimp only [t18902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37576_ok,t37577_ok,t37578_ok,t37579_ok,t37580_ok,t37581_ok]
  decide +kernel
def t18901 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t18901_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,7,4,0,5] [] [] t18901 = true := by
  decide +kernel
def t18900 : CertTree := (.branch false t37570 [(2,t37571),(3,t37572),(4,t37573),(7,t37574),(9,t37575)])
theorem t18900_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,6,0,4,0,5] [] [] t18900 = true := by
  dsimp only [t18900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37570_ok,t37571_ok,t37572_ok,t37573_ok,t37574_ok,t37575_ok]
  decide +kernel
def t18899 : CertTree := (.branch false t37564 [(2,t37565),(3,t37566),(5,t37567),(7,t37568),(9,t37569)])
theorem t18899_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,6,0,4,0,5] [] [] t18899 = true := by
  dsimp only [t18899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37564_ok,t37565_ok,t37566_ok,t37567_ok,t37568_ok,t37569_ok]
  decide +kernel
def t18898 : CertTree := (.branch false t37558 [(2,t37559),(4,t37560),(5,t37561),(7,t37562),(9,t37563)])
theorem t18898_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,6,0,4,0,5] [] [] t18898 = true := by
  dsimp only [t18898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37558_ok,t37559_ok,t37560_ok,t37561_ok,t37562_ok,t37563_ok]
  decide +kernel
def t18897 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t18897_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,6,0,4,0,5] [] [] t18897 = true := by
  decide +kernel
def t18896 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t18896_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,4,0,5] [7] [] t18896 = true := by
  decide +kernel
def t8794 : CertTree := (.dual 9997 [(370,p 0x5cb5245a9055344d2c418820c2),(741,p 0x5cb5245a904d13cd2c418820c2),(370,p 0x5cb5245a904d13cd24418820c2),(371,p 0x294a1a294a)] [])
theorem t8794_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,6,4,0,5] [] [] t8794 = true := by
  decide +kernel
def t8793 : CertTree := (.branch false t18896 [(2,t18897),(3,t18898),(4,t18899),(5,t18900),(7,t18901),(9,t18902)])
theorem t8793_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,0,4,0,5] [] [] t8793 = true := by
  dsimp only [t8793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18896_ok,t18897_ok,t18898_ok,t18899_ok,t18900_ok,t18901_ok,t18902_ok]
  decide +kernel
end Pure12L85
