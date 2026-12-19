import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157803 : CertTree := (.conflictDup 3 5 7 9)
theorem t157803_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,4,12,6,9,5] [] [] t157803 = true := by
  decide +kernel
def t157802 : CertTree := (.conflictDup 1 3 9 11)
theorem t157802_ok : checkTreeNode 12 85 13 [1,2,12,8,10,7,4,0,6,9,5] [] [] t157802 = true := by
  decide +kernel
def t157801 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157801_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,4,0,6,9,5] [12] [] t157801 = true := by
  decide +kernel
def t117973 : CertTree := (.conflictDup 3 5 7 9)
theorem t117973_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,11,6,7,5] [] [] t117973 = true := by
  decide +kernel
def t117972 : CertTree := (.conflictDup 1 3 8 10)
theorem t117972_ok : checkTreeNode 12 85 12 [1,2,11,8,9,10,4,0,6,7,5] [] [] t117972 = true := by
  decide +kernel
def t117971 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117971_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,0,6,7,5] [11] [] t117971 = true := by
  decide +kernel
def t117970 : CertTree := (.branch false t157801 [(2,t157802),(7,t157803)])
theorem t117970_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,4,0,6,9,5] [] [] t117970 = true := by
  dsimp only [t117970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157801_ok,t157802_ok,t157803_ok]
  decide +kernel
def t117969 : CertTree := (.conflictDup 6 8 8 10)
theorem t117969_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,4,11,6,9,5] [] [] t117969 = true := by
  decide +kernel
def t117968 : CertTree := (.conflictDup 0 3 9 11)
theorem t117968_ok : checkTreeNode 12 85 12 [1,2,11,7,10,8,4,0,6,9,5] [] [] t117968 = true := by
  decide +kernel
def t117967 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117967_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,4,0,6,9,5] [11] [] t117967 = true := by
  decide +kernel
def t117966 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117966_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,4,6,11,7,5] [] [] t117966 = true := by
  decide +kernel
def t117965 : CertTree := (.conflictDup 3 5 5 8)
theorem t117965_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,4,6,0,7,5] [] [] t117965 = true := by
  decide +kernel
def t117964 : CertTree := (.conflictDup 2 4 5 8)
theorem t117964_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,4,6,0,7,5] [] [] t117964 = true := by
  decide +kernel
def t117963 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117963_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,4,6,0,7,5] [11] [] t117963 = true := by
  decide +kernel
def t80058 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t80058_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,10,6,7,5] [] [] t80058 = true := by
  decide +kernel
def t80057 : CertTree := (.conflictDup 4 6 8 11)
theorem t80057_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,4,0,6,7,5] [] [] t80057 = true := by
  decide +kernel
def t80056 : CertTree := (.conflictDup 1 3 9 11)
theorem t80056_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,4,0,6,7,5] [] [] t80056 = true := by
  decide +kernel
def t80055 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80055_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,0,6,7,5] [10] [] t80055 = true := by
  decide +kernel
def t80054 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t80054_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,10,6,7,5] [] [] t80054 = true := by
  decide +kernel
def t80053 : CertTree := (.branch false t117971 [(2,t117972),(7,t117973)])
theorem t80053_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,4,0,6,7,5] [] [] t80053 = true := by
  dsimp only [t80053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117971_ok,t117972_ok,t117973_ok]
  decide +kernel
def t80052 : CertTree := (.conflictDup 1 3 9 11)
theorem t80052_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,4,0,6,7,5] [] [] t80052 = true := by
  decide +kernel
def t80051 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80051_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,0,6,7,5] [10] [] t80051 = true := by
  decide +kernel
def t80050 : CertTree := (.conflictDup 6 8 8 10)
theorem t80050_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,4,10,6,8,5] [] [] t80050 = true := by
  decide +kernel
def t80049 : CertTree := (.conflictDup 3 5 8 11)
theorem t80049_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,4,0,6,8,5] [] [] t80049 = true := by
  decide +kernel
def t80048 : CertTree := (.conflictDup 0 3 9 11)
theorem t80048_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,4,0,6,8,5] [] [] t80048 = true := by
  decide +kernel
def t80047 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80047_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,4,0,6,8,5] [10] [] t80047 = true := by
  decide +kernel
def t80046 : CertTree := (.conflictDup 6 8 8 10)
theorem t80046_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,4,10,6,8,5] [] [] t80046 = true := by
  decide +kernel
def t80045 : CertTree := (.conflictDup 3 5 8 11)
theorem t80045_ok : checkTreeNode 12 85 11 [1,2,0,9,10,7,4,0,6,8,5] [] [] t80045 = true := by
  decide +kernel
def t80044 : CertTree := (.conflictDup 0 3 9 11)
theorem t80044_ok : checkTreeNode 12 85 11 [1,2,10,9,0,7,4,0,6,8,5] [] [] t80044 = true := by
  decide +kernel
def t80043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80043_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,4,0,6,8,5] [10] [] t80043 = true := by
  decide +kernel
def t80042 : CertTree := (.conflictDup 6 8 9 11)
theorem t80042_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,4,10,6,9,5] [] [] t80042 = true := by
  decide +kernel
def t80041 : CertTree := (.advance 5 7 t117970)
theorem t80041_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,4,0,6,9,5] [] [] t80041 = true := by
  dsimp only [t80041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117970_ok]
  decide +kernel
def t80040 : CertTree := (.conflictDup 1 4 8 11)
theorem t80040_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,4,0,6,9,5] [] [] t80040 = true := by
  decide +kernel
def t80039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80039_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,4,0,6,9,5] [10] [] t80039 = true := by
  decide +kernel
def t80038 : CertTree := (.conflictDup 6 8 8 10)
theorem t80038_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,10,6,8,5] [] [] t80038 = true := by
  decide +kernel
def t80037 : CertTree := (.conflictDup 5 7 8 10)
theorem t80037_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,4,0,6,8,5] [] [] t80037 = true := by
  decide +kernel
def t80036 : CertTree := (.conflictDup 0 3 9 11)
theorem t80036_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,4,0,6,8,5] [] [] t80036 = true := by
  decide +kernel
def t80035 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80035_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,0,6,8,5] [10] [] t80035 = true := by
  decide +kernel
def t80034 : CertTree := (.conflictDup 6 8 8 10)
theorem t80034_ok : checkTreeNode 12 85 11 [1,2,9,0,7,0,4,10,6,8,5] [] [] t80034 = true := by
  decide +kernel
def t80033 : CertTree := (.conflictDup 5 7 8 10)
theorem t80033_ok : checkTreeNode 12 85 11 [1,2,9,0,7,10,4,0,6,8,5] [] [] t80033 = true := by
  decide +kernel
def t80032 : CertTree := (.conflictDup 2 4 8 11)
theorem t80032_ok : checkTreeNode 12 85 11 [1,2,9,10,7,0,4,0,6,8,5] [] [] t80032 = true := by
  decide +kernel
def t80031 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t80031_ok : checkTreeNode 12 85 11 [1,2,9,0,7,0,4,0,6,8,5] [10] [] t80031 = true := by
  decide +kernel
def t80030 : CertTree := (.conflictDup 6 8 8 10)
theorem t80030_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,10,6,8,5] [] [] t80030 = true := by
  decide +kernel
def t80029 : CertTree := (.conflictDup 4 6 8 11)
theorem t80029_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,4,0,6,8,5] [] [] t80029 = true := by
  decide +kernel
def t80028 : CertTree := (.conflictDup 0 3 9 11)
theorem t80028_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,4,0,6,8,5] [] [] t80028 = true := by
  decide +kernel
def t80027 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80027_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,0,6,8,5] [10] [] t80027 = true := by
  decide +kernel
def t80026 : CertTree := (.conflictDup 6 8 9 11)
theorem t80026_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,10,6,9,5] [] [] t80026 = true := by
  decide +kernel
def t80025 : CertTree := (.branch false t117967 [(2,t117968),(7,t117969)])
theorem t80025_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,4,0,6,9,5] [] [] t80025 = true := by
  dsimp only [t80025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117967_ok,t117968_ok,t117969_ok]
  decide +kernel
def t80024 : CertTree := (.conflictDup 0 4 8 11)
theorem t80024_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,4,0,6,9,5] [] [] t80024 = true := by
  decide +kernel
def t80023 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80023_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,0,6,9,5] [10] [] t80023 = true := by
  decide +kernel
def t80022 : CertTree := (.branch false t117963 [(2,t117964),(4,t117965),(8,t117966)])
theorem t80022_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,4,6,0,7,5] [] [] t80022 = true := by
  dsimp only [t80022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117963_ok,t117964_ok,t117965_ok,t117966_ok]
  decide +kernel
def t44236 : CertTree := (.conflictDup 6 8 8 10)
theorem t44236_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,6,7,5] [] [] t44236 = true := by
  decide +kernel
def t44235 : CertTree := (.conflictDup 5 7 8 10)
theorem t44235_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,6,7,5] [] [] t44235 = true := by
  decide +kernel
def t44234 : CertTree := (.branch false t80055 [(2,t80056),(5,t80057),(7,t80058)])
theorem t44234_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,6,7,5] [] [] t44234 = true := by
  dsimp only [t44234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80055_ok,t80056_ok,t80057_ok,t80058_ok]
  decide +kernel
def t44233 : CertTree := (.conflictDup 0 3 9 11)
theorem t44233_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,6,7,5] [] [] t44233 = true := by
  decide +kernel
def t44232 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44232_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,6,7,5] [9] [] t44232 = true := by
  decide +kernel
def t44231 : CertTree := (.conflictDup 6 8 8 10)
theorem t44231_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,9,6,7,5] [] [] t44231 = true := by
  decide +kernel
def t44230 : CertTree := (.conflictDup 5 7 8 10)
theorem t44230_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,0,6,7,5] [] [] t44230 = true := by
  decide +kernel
def t44229 : CertTree := (.branch false t80051 [(2,t80052),(5,t80053),(7,t80054)])
theorem t44229_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,0,6,7,5] [] [] t44229 = true := by
  dsimp only [t44229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80051_ok,t80052_ok,t80053_ok,t80054_ok]
  decide +kernel
def t44228 : CertTree := (.conflictDup 0 3 9 11)
theorem t44228_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,0,6,7,5] [] [] t44228 = true := by
  decide +kernel
def t44227 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44227_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,0,6,7,5] [9] [] t44227 = true := by
  decide +kernel
def t44226 : CertTree := (.conflictDup 6 8 9 11)
theorem t44226_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,4,9,6,8,5] [] [] t44226 = true := by
  decide +kernel
def t44225 : CertTree := (.branch false t80047 [(2,t80048),(3,t80049),(7,t80050)])
theorem t44225_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,4,0,6,8,5] [] [] t44225 = true := by
  dsimp only [t44225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80047_ok,t80048_ok,t80049_ok,t80050_ok]
  decide +kernel
def t44224 : CertTree := (.branch false t80043 [(2,t80044),(4,t80045),(7,t80046)])
theorem t44224_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,4,0,6,8,5] [] [] t44224 = true := by
  dsimp only [t44224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80043_ok,t80044_ok,t80045_ok,t80046_ok]
  decide +kernel
def t44223 : CertTree := (.conflictDup 1 3 5 7)
theorem t44223_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,4,0,6,8,5] [] [] t44223 = true := by
  decide +kernel
def t44222 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44222_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,4,0,6,8,5] [9] [] t44222 = true := by
  decide +kernel
def t44221 : CertTree := (.conflictDup 4 6 8 10)
theorem t44221_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,4,0,6,9,5] [] [] t44221 = true := by
  decide +kernel
def t44220 : CertTree := (.conflictDup 4 6 7 9)
theorem t44220_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,4,9,6,0,5] [] [] t44220 = true := by
  decide +kernel
def t44219 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44219_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,4,0,6,0,5] [] [] t44219 = true := by
  decide +kernel
def t44218 : CertTree := (.conflictDup 1 3 5 7)
theorem t44218_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,4,0,6,0,5] [] [] t44218 = true := by
  decide +kernel
def t44217 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44217_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,4,0,6,0,5] [9] [] t44217 = true := by
  decide +kernel
def t44216 : CertTree := (.branch false t80039 [(2,t80040),(4,t80041),(7,t80042)])
theorem t44216_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,4,0,6,9,5] [] [] t44216 = true := by
  dsimp only [t44216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80039_ok,t80040_ok,t80041_ok,t80042_ok]
  decide +kernel
def t44215 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t44215_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,4,9,6,0,5] [] [] t44215 = true := by
  decide +kernel
def t44214 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44214_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,4,0,6,0,5] [] [] t44214 = true := by
  decide +kernel
def t44213 : CertTree := (.conflictDup 1 3 5 7)
theorem t44213_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,4,0,6,0,5] [] [] t44213 = true := by
  decide +kernel
def t44212 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44212_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,4,0,6,0,5] [9] [] t44212 = true := by
  decide +kernel
def t44211 : CertTree := (.conflictDup 6 8 9 11)
theorem t44211_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,9,6,8,5] [] [] t44211 = true := by
  decide +kernel
def t44210 : CertTree := (.conflictDup 5 7 9 11)
theorem t44210_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,0,6,8,5] [] [] t44210 = true := by
  decide +kernel
def t44209 : CertTree := (.branch false t80035 [(2,t80036),(5,t80037),(7,t80038)])
theorem t44209_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,0,6,8,5] [] [] t44209 = true := by
  dsimp only [t44209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80035_ok,t80036_ok,t80037_ok,t80038_ok]
  decide +kernel
def t44208 : CertTree := (.branch false t80031 [(3,t80032),(5,t80033),(7,t80034)])
theorem t44208_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,0,6,8,5] [] [] t44208 = true := by
  dsimp only [t44208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80031_ok,t80032_ok,t80033_ok,t80034_ok]
  decide +kernel
def t44207 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44207_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,0,6,8,5] [9] [] t44207 = true := by
  decide +kernel
def t44206 : CertTree := (.conflictDup 4 6 8 10)
theorem t44206_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,6,9,5] [] [] t44206 = true := by
  decide +kernel
def t44205 : CertTree := (.conflictDup 4 6 7 9)
theorem t44205_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,9,6,0,5] [] [] t44205 = true := by
  decide +kernel
def t44204 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44204_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,4,0,6,0,5] [] [] t44204 = true := by
  decide +kernel
def t44203 : CertTree := (.conflictDup 0 3 5 7)
theorem t44203_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,4,0,6,0,5] [] [] t44203 = true := by
  decide +kernel
def t44202 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44202_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,6,0,5] [9] [] t44202 = true := by
  decide +kernel
def t44201 : CertTree := (.conflictDup 3 5 8 10)
theorem t44201_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,6,9,5] [] [] t44201 = true := by
  decide +kernel
def t44200 : CertTree := (.conflictDup 3 5 7 9)
theorem t44200_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,9,6,0,5] [] [] t44200 = true := by
  decide +kernel
def t44199 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44199_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,4,0,6,0,5] [] [] t44199 = true := by
  decide +kernel
def t44198 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44198_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,4,0,6,0,5] [] [] t44198 = true := by
  decide +kernel
def t44197 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44197_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,6,0,5] [9] [] t44197 = true := by
  decide +kernel
def t44196 : CertTree := (.conflictDup 6 8 9 11)
theorem t44196_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,9,6,8,5] [] [] t44196 = true := by
  decide +kernel
def t44195 : CertTree := (.conflictDup 5 7 9 11)
theorem t44195_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,4,0,6,8,5] [] [] t44195 = true := by
  decide +kernel
def t44194 : CertTree := (.branch false t80027 [(2,t80028),(5,t80029),(7,t80030)])
theorem t44194_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,4,0,6,8,5] [] [] t44194 = true := by
  dsimp only [t44194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80027_ok,t80028_ok,t80029_ok,t80030_ok]
  decide +kernel
def t44193 : CertTree := (.conflictDup 0 4 8 11)
theorem t44193_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,4,0,6,8,5] [] [] t44193 = true := by
  decide +kernel
def t44192 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44192_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,0,6,8,5] [9] [] t44192 = true := by
  decide +kernel
def t44191 : CertTree := (.branch false t80023 [(2,t80024),(4,t80025),(7,t80026)])
theorem t44191_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,6,9,5] [] [] t44191 = true := by
  dsimp only [t44191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80023_ok,t80024_ok,t80025_ok,t80026_ok]
  decide +kernel
def t44190 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t44190_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,9,6,0,5] [] [] t44190 = true := by
  decide +kernel
def t44189 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44189_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,4,0,6,0,5] [] [] t44189 = true := by
  decide +kernel
def t44188 : CertTree := (.conflictDup 0 3 5 7)
theorem t44188_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,4,0,6,0,5] [] [] t44188 = true := by
  decide +kernel
def t44187 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44187_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,6,0,5] [9] [] t44187 = true := by
  decide +kernel
def t44186 : CertTree := (.conflictDup 3 5 8 10)
theorem t44186_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,6,9,5] [] [] t44186 = true := by
  decide +kernel
def t44185 : CertTree := (.conflictDup 3 5 7 9)
theorem t44185_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,9,6,0,5] [] [] t44185 = true := by
  decide +kernel
def t44184 : CertTree := (.dual 9999 [(833,p 0x5cb524b948389418420a2c518828c2),(278,p 0x2e5a9254941c420c2c518828c2)] [])
theorem t44184_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,4,0,6,0,5] [] [] t44184 = true := by
  decide +kernel
def t44183 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44183_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,4,0,6,0,5] [] [] t44183 = true := by
  decide +kernel
def t44182 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44182_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,6,0,5] [9] [] t44182 = true := by
  decide +kernel
def t44181 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44181_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,6,9,7,5] [] [] t44181 = true := by
  decide +kernel
def t44180 : CertTree := (.advance 6 8 t80022)
theorem t44180_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,6,0,7,5] [] [] t44180 = true := by
  dsimp only [t44180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80022_ok]
  decide +kernel
def t44179 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44179_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,6,0,7,5] [] [] t44179 = true := by
  decide +kernel
def t44178 : CertTree := (.conflictDup 0 3 9 11)
theorem t44178_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,6,0,7,5] [] [] t44178 = true := by
  decide +kernel
def t44177 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44177_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,6,0,7,5] [9] [] t44177 = true := by
  decide +kernel
def t22370 : CertTree := (.conflictDup 6 8 9 11)
theorem t22370_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,6,7,5] [] [] t22370 = true := by
  decide +kernel
def t22369 : CertTree := (.conflictDup 5 7 9 11)
theorem t22369_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,6,7,5] [] [] t22369 = true := by
  decide +kernel
def t22368 : CertTree := (.branch false t44232 [(2,t44233),(3,t44234),(5,t44235),(7,t44236)])
theorem t22368_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,6,7,5] [] [] t22368 = true := by
  dsimp only [t22368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44232_ok,t44233_ok,t44234_ok,t44235_ok,t44236_ok]
  decide +kernel
def t22367 : CertTree := (.branch false t44227 [(2,t44228),(4,t44229),(5,t44230),(7,t44231)])
theorem t22367_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,6,7,5] [] [] t22367 = true := by
  dsimp only [t22367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44227_ok,t44228_ok,t44229_ok,t44230_ok,t44231_ok]
  decide +kernel
def t22366 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t22366_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,6,7,5] [] [] t22366 = true := by
  decide +kernel
def t22365 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22365_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,6,7,5] [8] [] t22365 = true := by
  decide +kernel
def t22364 : CertTree := (.branch false t44222 [(2,t44223),(3,t44224),(4,t44225),(7,t44226)])
theorem t22364_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,0,6,8,5] [] [] t22364 = true := by
  dsimp only [t22364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44222_ok,t44223_ok,t44224_ok,t44225_ok,t44226_ok]
  decide +kernel
def t22363 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22363_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,8,6,0,5] [] [] t22363 = true := by
  decide +kernel
def t22362 : CertTree := (.branch false t44217 [(2,t44218),(3,t44219),(7,t44220),(9,t44221)])
theorem t22362_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,4,0,6,0,5] [] [] t22362 = true := by
  dsimp only [t22362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44217_ok,t44218_ok,t44219_ok,t44220_ok,t44221_ok]
  decide +kernel
def t22361 : CertTree := (.branch false t44212 [(2,t44213),(4,t44214),(7,t44215),(9,t44216)])
theorem t22361_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,4,0,6,0,5] [] [] t22361 = true := by
  dsimp only [t22361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44212_ok,t44213_ok,t44214_ok,t44215_ok,t44216_ok]
  decide +kernel
def t22360 : CertTree := (.conflictDup 0 3 5 7)
theorem t22360_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,4,0,6,0,5] [] [] t22360 = true := by
  decide +kernel
def t22359 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22359_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,0,6,0,5] [8] [] t22359 = true := by
  decide +kernel
def t22358 : CertTree := (.branch false t44207 [(2,t44208),(3,t44209),(5,t44210),(7,t44211)])
theorem t22358_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,6,8,5] [] [] t22358 = true := by
  dsimp only [t22358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44207_ok,t44208_ok,t44209_ok,t44210_ok,t44211_ok]
  decide +kernel
def t22357 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22357_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,8,6,0,5] [] [] t22357 = true := by
  decide +kernel
def t22356 : CertTree := (.branch false t44202 [(2,t44203),(3,t44204),(7,t44205),(9,t44206)])
theorem t22356_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,4,0,6,0,5] [] [] t22356 = true := by
  dsimp only [t22356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44202_ok,t44203_ok,t44204_ok,t44205_ok,t44206_ok]
  decide +kernel
def t22355 : CertTree := (.branch false t44197 [(2,t44198),(5,t44199),(7,t44200),(9,t44201)])
theorem t22355_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,4,0,6,0,5] [] [] t22355 = true := by
  dsimp only [t22355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44197_ok,t44198_ok,t44199_ok,t44200_ok,t44201_ok]
  decide +kernel
def t22354 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t22354_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,4,0,6,0,5] [] [] t22354 = true := by
  decide +kernel
def t22353 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22353_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,6,0,5] [8] [] t22353 = true := by
  decide +kernel
def t22352 : CertTree := (.branch false t44192 [(2,t44193),(4,t44194),(5,t44195),(7,t44196)])
theorem t22352_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,6,8,5] [] [] t22352 = true := by
  dsimp only [t22352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44192_ok,t44193_ok,t44194_ok,t44195_ok,t44196_ok]
  decide +kernel
def t22351 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t22351_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,8,6,0,5] [] [] t22351 = true := by
  decide +kernel
def t22350 : CertTree := (.branch false t44187 [(2,t44188),(4,t44189),(7,t44190),(9,t44191)])
theorem t22350_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,4,0,6,0,5] [] [] t22350 = true := by
  dsimp only [t22350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44187_ok,t44188_ok,t44189_ok,t44190_ok,t44191_ok]
  decide +kernel
def t22349 : CertTree := (.branch false t44182 [(2,t44183),(5,t44184),(7,t44185),(9,t44186)])
theorem t22349_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,4,0,6,0,5] [] [] t22349 = true := by
  dsimp only [t22349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44182_ok,t44183_ok,t44184_ok,t44185_ok,t44186_ok]
  decide +kernel
def t22348 : CertTree := (.dual 10002 [(55,p 0x172d492e5a0e4d11ca40c51862883142),(164,p 0x172d492e5a0e4d11ca40c51852882942),(54,p 0x172d492e4a0e45118a40c51852882942),(765,p 0x5cb524b9283913c62902946),(55,p 0x5cb524a9083913c62902946),(492,p 0x2e5a9244841c79a2948),(328,p 0x5a9421081e294a),(218,p 0x5a9421081a294a)] [])
theorem t22348_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,4,0,6,0,5] [] [] t22348 = true := by
  decide +kernel
def t22347 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t22347_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,6,0,5] [8] [] t22347 = true := by
  decide +kernel
def t22346 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t22346_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,6,8,7,5] [] [] t22346 = true := by
  decide +kernel
def t22345 : CertTree := (.conflictDup 5 7 9 11)
theorem t22345_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,6,0,7,5] [] [] t22345 = true := by
  decide +kernel
def t22344 : CertTree := (.dual 9999 [(952,p 0xb96940b49c990628f2c518828c2),(477,p 0x94a478c62891c318818c2)] [])
theorem t22344_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,6,0,7,5] [] [] t22344 = true := by
  decide +kernel
def t22343 : CertTree := (.branch false t44177 [(2,t44178),(4,t44179),(5,t44180),(8,t44181)])
theorem t22343_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,6,0,7,5] [] [] t22343 = true := by
  dsimp only [t22343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44177_ok,t44178_ok,t44179_ok,t44180_ok,t44181_ok]
  decide +kernel
def t22342 : CertTree := (.conflictDup 1 3 6 8)
theorem t22342_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,6,0,7,5] [] [] t22342 = true := by
  decide +kernel
def t22341 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t22341_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,6,0,7,5] [8] [] t22341 = true := by
  decide +kernel
def t10818 : CertTree := (.branch false t22365 [(2,t22366),(3,t22367),(4,t22368),(5,t22369),(7,t22370)])
theorem t10818_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,6,7,5] [] [] t10818 = true := by
  dsimp only [t10818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22365_ok,t22366_ok,t22367_ok,t22368_ok,t22369_ok,t22370_ok]
  decide +kernel
def t10817 : CertTree := (.dual 10000 [(526,p 0x2e5a922d4816a39344f34518828c2),(527,p 0x172d4916a4113cd24418820c2),(526,p 0xb96a48f34b1c318818c2)] [])
theorem t10817_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,6,0,5] [] [] t10817 = true := by
  decide +kernel
def t10816 : CertTree := (.branch false t22359 [(2,t22360),(3,t22361),(4,t22362),(7,t22363),(9,t22364)])
theorem t10816_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,6,0,5] [] [] t10816 = true := by
  dsimp only [t10816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22359_ok,t22360_ok,t22361_ok,t22362_ok,t22363_ok,t22364_ok]
  decide +kernel
def t10815 : CertTree := (.branch false t22353 [(2,t22354),(3,t22355),(5,t22356),(7,t22357),(9,t22358)])
theorem t10815_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,6,0,5] [] [] t10815 = true := by
  dsimp only [t10815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22353_ok,t22354_ok,t22355_ok,t22356_ok,t22357_ok,t22358_ok]
  decide +kernel
def t10814 : CertTree := (.branch false t22347 [(2,t22348),(4,t22349),(5,t22350),(7,t22351),(9,t22352)])
theorem t10814_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,6,0,5] [] [] t10814 = true := by
  dsimp only [t10814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22347_ok,t22348_ok,t22349_ok,t22350_ok,t22351_ok,t22352_ok]
  decide +kernel
def t10813 : CertTree := (.dual 10000 [(1951,p 0x2e5a924c941c79e58841842082102),(244,p 0x2e52924c941c79a2108),(244,p 0xb94a49325071e314a),(244,p 0x2e529221081e294a)] [])
theorem t10813_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,6,0,5] [] [] t10813 = true := by
  decide +kernel
def t10812 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t10812_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,6,0,5] [7] [] t10812 = true := by
  decide +kernel
def t10811 : CertTree := (.branch false t22341 [(2,t22342),(3,t22343),(4,t22344),(5,t22345),(8,t22346)])
theorem t10811_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,6,0,7,5] [] [] t10811 = true := by
  dsimp only [t10811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22341_ok,t22342_ok,t22343_ok,t22344_ok,t22345_ok,t22346_ok]
  decide +kernel
def t10810 : CertTree := (.dual 10000 [(526,p 0x2e5a922d4816a39344f34518828c2),(527,p 0x172d4916a4113cd24418820c2),(526,p 0xb96a48f34b1c318818c2)] [])
theorem t10810_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,6,7,0,5] [] [] t10810 = true := by
  decide +kernel
def t10809 : CertTree := (.dual 10002 [(444,p 0x2eb96940b49c524c4512c518828c2),(445,p 0x2eb96940b49c4a4c44f2c518828c2),(667,p 0x2e4a522c91c318818c2)] [])
theorem t10809_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,6,0,0,5] [] [] t10809 = true := by
  decide +kernel
def t10808 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(477,p 0x5c94a478c62891c318818c2)] [])
theorem t10808_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,6,0,0,5] [] [] t10808 = true := by
  decide +kernel
def t10807 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10807_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,6,0,0,5] [] [] t10807 = true := by
  decide +kernel
def t10806 : CertTree := (.conflictDup 0 3 6 8)
theorem t10806_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,6,0,0,5] [] [] t10806 = true := by
  decide +kernel
def t10805 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10805_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,6,0,0,5] [7] [] t10805 = true := by
  decide +kernel
def t4418 : CertTree := (.branch false t10812 [(2,t10813),(3,t10814),(4,t10815),(5,t10816),(7,t10817),(9,t10818)])
theorem t4418_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,6,0,5] [] [] t4418 = true := by
  dsimp only [t4418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10812_ok,t10813_ok,t10814_ok,t10815_ok,t10816_ok,t10817_ok,t10818_ok]
  decide +kernel
def t4417 : CertTree := (.branch false t10805 [(2,t10806),(3,t10807),(4,t10808),(5,t10809),(8,t10810),(9,t10811)])
theorem t4417_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,6,0,0,5] [] [] t4417 = true := by
  dsimp only [t4417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10805_ok,t10806_ok,t10807_ok,t10808_ok,t10809_ok,t10810_ok,t10811_ok]
  decide +kernel
end Pure12L85
