import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202325 : CertTree := (.conflictDup 3 7 7 11)
theorem t202325_ok : checkTreeNode 12 85 15 [1,3,0,9,13,2,8,14,7,5,6] [] [] t202325 = true := by
  decide +kernel
def t202324 : CertTree := (.conflictDup 0 3 8 11)
theorem t202324_ok : checkTreeNode 12 85 15 [1,3,14,9,13,2,8,0,7,5,6] [] [] t202324 = true := by
  decide +kernel
def t202323 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202323_ok : checkTreeNode 12 85 15 [1,3,0,9,13,2,8,0,7,5,6] [14] [] t202323 = true := by
  decide +kernel
def t188407 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t188407_ok : checkTreeNode 12 85 14 [1,3,0,9,0,2,8,13,7,5,6] [] [] t188407 = true := by
  decide +kernel
def t188406 : CertTree := (.branch false t202323 [(2,t202324),(7,t202325)])
theorem t188406_ok : checkTreeNode 12 85 14 [1,3,0,9,13,2,8,0,7,5,6] [] [] t188406 = true := by
  dsimp only [t188406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202323_ok,t202324_ok,t202325_ok]
  decide +kernel
def t188405 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t188405_ok : checkTreeNode 12 85 14 [1,3,13,9,0,2,8,0,7,5,6] [] [] t188405 = true := by
  decide +kernel
def t188404 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188404_ok : checkTreeNode 12 85 14 [1,3,0,9,0,2,8,0,7,5,6] [13] [] t188404 = true := by
  decide +kernel
def t161354 : CertTree := (.branch false t188404 [(2,t188405),(4,t188406),(7,t188407)])
theorem t161354_ok : checkTreeNode 12 85 13 [1,3,0,9,0,2,8,0,7,5,6] [] [] t161354 = true := by
  dsimp only [t161354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188404_ok,t188405_ok,t188406_ok,t188407_ok]
  decide +kernel
def t161353 : CertTree := (.conflictDup 5 7 8 10)
theorem t161353_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,12,7,9,5,6] [] [] t161353 = true := by
  decide +kernel
def t161352 : CertTree := (.conflictDup 3 5 8 11)
theorem t161352_ok : checkTreeNode 12 85 13 [1,3,0,12,8,2,0,7,9,5,6] [] [] t161352 = true := by
  decide +kernel
def t161351 : CertTree := (.conflictDup 0 3 7 9)
theorem t161351_ok : checkTreeNode 12 85 13 [1,3,12,0,8,2,0,7,9,5,6] [] [] t161351 = true := by
  decide +kernel
def t161350 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161350_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,0,7,9,5,6] [12] [] t161350 = true := by
  decide +kernel
def t161349 : CertTree := (.conflictDup 6 8 8 11)
theorem t161349_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,12,8,5,6] [] [] t161349 = true := by
  decide +kernel
def t161348 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t161348_ok : checkTreeNode 12 85 13 [1,3,0,10,12,2,7,0,8,5,6] [] [] t161348 = true := by
  decide +kernel
def t161347 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t161347_ok : checkTreeNode 12 85 13 [1,3,12,10,0,2,7,0,8,5,6] [] [] t161347 = true := by
  decide +kernel
def t161346 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161346_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,0,8,5,6] [12] [] t161346 = true := by
  decide +kernel
def t161345 : CertTree := (.conflictDup 5 8 8 11)
theorem t161345_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,12,10,5,6] [] [] t161345 = true := by
  decide +kernel
def t161344 : CertTree := (.conflictDup 4 7 8 11)
theorem t161344_ok : checkTreeNode 12 85 13 [1,3,0,8,12,2,7,0,10,5,6] [] [] t161344 = true := by
  decide +kernel
def t161343 : CertTree := (.conflictDup 1 3 8 10)
theorem t161343_ok : checkTreeNode 12 85 13 [1,3,12,8,0,2,7,0,10,5,6] [] [] t161343 = true := by
  decide +kernel
def t161342 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161342_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,0,10,5,6] [12] [] t161342 = true := by
  decide +kernel
def t161341 : CertTree := (.conflictDup 4 7 8 11)
theorem t161341_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,12,8,10,5,6] [] [] t161341 = true := by
  decide +kernel
def t161340 : CertTree := (.conflictDup 3 6 8 11)
theorem t161340_ok : checkTreeNode 12 85 13 [1,3,0,12,7,2,0,8,10,5,6] [] [] t161340 = true := by
  decide +kernel
def t161339 : CertTree := (.conflictDup 1 3 8 10)
theorem t161339_ok : checkTreeNode 12 85 13 [1,3,12,0,7,2,0,8,10,5,6] [] [] t161339 = true := by
  decide +kernel
def t161338 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161338_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,0,8,10,5,6] [12] [] t161338 = true := by
  decide +kernel
def t161337 : CertTree := (.conflictDup 6 8 8 11)
theorem t161337_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,12,9,5,6] [] [] t161337 = true := by
  decide +kernel
def t161336 : CertTree := (.conflictDup 4 6 8 10)
theorem t161336_ok : checkTreeNode 12 85 13 [1,3,0,7,12,2,8,0,9,5,6] [] [] t161336 = true := by
  decide +kernel
def t161335 : CertTree := (.dual 5 [(1,p 0x26420e21061e3148),(1,p 0x4210)] [])
theorem t161335_ok : checkTreeNode 12 85 13 [1,3,12,7,0,2,8,0,9,5,6] [] [] t161335 = true := by
  decide +kernel
def t161334 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161334_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,0,9,5,6] [12] [] t161334 = true := by
  decide +kernel
def t123102 : CertTree := (.advance 8 10 t161354)
theorem t123102_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,0,7,5,6] [] [] t123102 = true := by
  dsimp only [t123102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161354_ok]
  decide +kernel
def t123101 : CertTree := (.branch false t161350 [(2,t161351),(3,t161352),(6,t161353)])
theorem t123101_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,7,9,5,6] [] [] t123101 = true := by
  dsimp only [t123101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161350_ok,t161351_ok,t161352_ok,t161353_ok]
  decide +kernel
def t123100 : CertTree := (.branch false t161346 [(2,t161347),(4,t161348),(7,t161349)])
theorem t123100_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,7,0,8,5,6] [] [] t123100 = true := by
  dsimp only [t123100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161346_ok,t161347_ok,t161348_ok,t161349_ok]
  decide +kernel
def t123099 : CertTree := (.branch false t161342 [(2,t161343),(4,t161344),(7,t161345)])
theorem t123099_ok : checkTreeNode 12 85 12 [1,3,0,8,0,2,7,0,10,5,6] [] [] t123099 = true := by
  dsimp only [t123099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161342_ok,t161343_ok,t161344_ok,t161345_ok]
  decide +kernel
def t123098 : CertTree := (.branch false t161338 [(2,t161339),(3,t161340),(6,t161341)])
theorem t123098_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,0,8,10,5,6] [] [] t123098 = true := by
  dsimp only [t123098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161338_ok,t161339_ok,t161340_ok,t161341_ok]
  decide +kernel
def t123097 : CertTree := (.branch false t161334 [(2,t161335),(4,t161336),(7,t161337)])
theorem t123097_ok : checkTreeNode 12 85 12 [1,3,0,7,0,2,8,0,9,5,6] [] [] t123097 = true := by
  dsimp only [t123097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161334_ok,t161335_ok,t161336_ok,t161337_ok]
  decide +kernel
def t86052 : CertTree := (.advance 9 11 t123102)
theorem t86052_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,8,0,7,5,6] [] [] t86052 = true := by
  dsimp only [t86052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123102_ok]
  decide +kernel
def t86051 : CertTree := (.advance 9 11 t123101)
theorem t86051_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,7,9,5,6] [] [] t86051 = true := by
  dsimp only [t86051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123101_ok]
  decide +kernel
def t86050 : CertTree := (.conflictDup 5 8 8 11)
theorem t86050_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,10,8,5,6] [] [] t86050 = true := by
  decide +kernel
def t86049 : CertTree := (.conflictDup 4 7 8 11)
theorem t86049_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,7,0,8,5,6] [] [] t86049 = true := by
  decide +kernel
def t86048 : CertTree := (.advance 9 11 t123100)
theorem t86048_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,7,0,8,5,6] [] [] t86048 = true := by
  dsimp only [t86048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123100_ok]
  decide +kernel
def t86047 : CertTree := (.conflictDup 1 3 8 10)
theorem t86047_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,7,0,8,5,6] [] [] t86047 = true := by
  decide +kernel
def t86046 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86046_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,0,8,5,6] [10] [] t86046 = true := by
  decide +kernel
def t86045 : CertTree := (.advance 9 11 t123099)
theorem t86045_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,0,10,5,6] [] [] t86045 = true := by
  dsimp only [t86045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123099_ok]
  decide +kernel
def t86044 : CertTree := (.dual 10003 [(323,p 0x5cb4a05a4e2d262641483c618830c2),(967,p 0x2e525025271e314824418820c2)] [])
theorem t86044_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,10,0,5,6] [] [] t86044 = true := by
  decide +kernel
def t86043 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t86043_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,7,0,0,5,6] [] [] t86043 = true := by
  decide +kernel
def t86042 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86042_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,7,0,0,5,6] [] [] t86042 = true := by
  decide +kernel
def t86041 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86041_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,0,0,5,6] [10] [] t86041 = true := by
  decide +kernel
def t86040 : CertTree := (.advance 9 11 t123098)
theorem t86040_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,8,10,5,6] [] [] t86040 = true := by
  dsimp only [t86040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123098_ok]
  decide +kernel
def t86039 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t86039_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,10,8,0,5,6] [] [] t86039 = true := by
  decide +kernel
def t86038 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t86038_ok : checkTreeNode 12 85 11 [1,3,0,10,7,2,0,8,0,5,6] [] [] t86038 = true := by
  decide +kernel
def t86037 : CertTree := (.dual 9998 [(588,p 0x5cb4a0992730839478c41862083102),(2353,p 0x52523c73982108)] [])
theorem t86037_ok : checkTreeNode 12 85 11 [1,3,10,0,7,2,0,8,0,5,6] [] [] t86037 = true := by
  decide +kernel
def t86036 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86036_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,8,0,5,6] [10] [] t86036 = true := by
  decide +kernel
def t86035 : CertTree := (.conflictDup 6 8 8 11)
theorem t86035_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,10,9,8,5,6] [] [] t86035 = true := by
  decide +kernel
def t86034 : CertTree := (.conflictDup 3 6 8 11)
theorem t86034_ok : checkTreeNode 12 85 11 [1,3,0,7,10,2,0,9,8,5,6] [] [] t86034 = true := by
  decide +kernel
def t86033 : CertTree := (.conflictDup 1 3 8 10)
theorem t86033_ok : checkTreeNode 12 85 11 [1,3,10,7,0,2,0,9,8,5,6] [] [] t86033 = true := by
  decide +kernel
def t86032 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86032_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,0,9,8,5,6] [10] [] t86032 = true := by
  decide +kernel
def t86031 : CertTree := (.advance 9 11 t123097)
theorem t86031_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,8,0,9,5,6] [] [] t86031 = true := by
  dsimp only [t86031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123097_ok]
  decide +kernel
def t50226 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50226_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,9,7,5,6] [] [] t50226 = true := by
  decide +kernel
def t50225 : CertTree := (.conflictDup 4 6 9 11)
theorem t50225_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,8,0,7,5,6] [] [] t50225 = true := by
  decide +kernel
def t50224 : CertTree := (.advance 5 7 t86052)
theorem t50224_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,8,0,7,5,6] [] [] t50224 = true := by
  dsimp only [t50224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86052_ok]
  decide +kernel
def t50223 : CertTree := (.conflictDup 1 3 8 10)
theorem t50223_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,8,0,7,5,6] [] [] t50223 = true := by
  decide +kernel
def t50222 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50222_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,0,7,5,6] [9] [] t50222 = true := by
  decide +kernel
def t50221 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(833,p 0x314a)] [])
theorem t50221_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,9,7,5,6] [] [] t50221 = true := by
  decide +kernel
def t50220 : CertTree := (.conflictDup 5 7 9 11)
theorem t50220_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,0,7,5,6] [] [] t50220 = true := by
  decide +kernel
def t50219 : CertTree := (.conflictDup 4 6 9 11)
theorem t50219_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,0,7,5,6] [] [] t50219 = true := by
  decide +kernel
def t50218 : CertTree := (.conflictDup 1 3 8 10)
theorem t50218_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,0,7,5,6] [] [] t50218 = true := by
  decide +kernel
def t50217 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50217_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,0,7,5,6] [9] [] t50217 = true := by
  decide +kernel
def t50216 : CertTree := (.advance 4 6 t86051)
theorem t50216_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,9,5,6] [] [] t50216 = true := by
  dsimp only [t50216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86051_ok]
  decide +kernel
def t50215 : CertTree := (.conflictDup 5 7 9 11)
theorem t50215_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,7,0,5,6] [] [] t50215 = true := by
  decide +kernel
def t50214 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50214_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,7,0,5,6] [] [] t50214 = true := by
  decide +kernel
def t50213 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t50213_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,7,0,5,6] [] [] t50213 = true := by
  decide +kernel
def t50212 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50212_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,0,5,6] [9] [] t50212 = true := by
  decide +kernel
def t50211 : CertTree := (.dual 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] [])
theorem t50211_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,7,9,5,6] [] [] t50211 = true := by
  decide +kernel
def t50210 : CertTree := (.conflictDup 5 7 9 11)
theorem t50210_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,7,0,5,6] [] [] t50210 = true := by
  decide +kernel
def t50209 : CertTree := (.conflictDup 4 6 9 11)
theorem t50209_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,7,0,5,6] [] [] t50209 = true := by
  decide +kernel
def t50208 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t50208_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,7,0,5,6] [] [] t50208 = true := by
  decide +kernel
def t50207 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50207_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,7,0,5,6] [9] [] t50207 = true := by
  decide +kernel
def t50206 : CertTree := (.branch false t86046 [(2,t86047),(3,t86048),(4,t86049),(7,t86050)])
theorem t50206_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,7,0,8,5,6] [] [] t50206 = true := by
  dsimp only [t50206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86046_ok,t86047_ok,t86048_ok,t86049_ok,t86050_ok]
  decide +kernel
def t50205 : CertTree := (.branch false t86041 [(2,t86042),(4,t86043),(7,t86044),(8,t86045)])
theorem t50205_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,7,0,0,5,6] [] [] t50205 = true := by
  dsimp only [t50205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86041_ok,t86042_ok,t86043_ok,t86044_ok,t86045_ok]
  decide +kernel
def t50204 : CertTree := (.branch false t86036 [(2,t86037),(3,t86038),(6,t86039),(8,t86040)])
theorem t50204_ok : checkTreeNode 12 85 10 [1,3,0,0,7,2,0,8,0,5,6] [] [] t50204 = true := by
  dsimp only [t50204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86036_ok,t86037_ok,t86038_ok,t86039_ok,t86040_ok]
  decide +kernel
def t50203 : CertTree := (.branch false t86032 [(2,t86033),(4,t86034),(6,t86035)])
theorem t50203_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,9,8,5,6] [] [] t50203 = true := by
  dsimp only [t50203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86032_ok,t86033_ok,t86034_ok,t86035_ok]
  decide +kernel
def t50202 : CertTree := (.conflictDup 5 7 9 11)
theorem t50202_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,0,8,5,6] [] [] t50202 = true := by
  decide +kernel
def t50201 : CertTree := (.conflictDup 4 6 9 11)
theorem t50201_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,0,8,5,6] [] [] t50201 = true := by
  decide +kernel
def t50200 : CertTree := (.conflictDup 1 4 8 11)
theorem t50200_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,0,8,5,6] [] [] t50200 = true := by
  decide +kernel
def t50199 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50199_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,0,8,5,6] [9] [] t50199 = true := by
  decide +kernel
def t50198 : CertTree := (.dual 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] [])
theorem t50198_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,8,9,5,6] [] [] t50198 = true := by
  decide +kernel
def t50197 : CertTree := (.conflictDup 5 7 9 11)
theorem t50197_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,8,0,5,6] [] [] t50197 = true := by
  decide +kernel
def t50196 : CertTree := (.conflictDup 4 6 9 11)
theorem t50196_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,8,0,5,6] [] [] t50196 = true := by
  decide +kernel
def t50195 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t50195_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,8,0,5,6] [] [] t50195 = true := by
  decide +kernel
def t50194 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50194_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,8,0,5,6] [9] [] t50194 = true := by
  decide +kernel
def t50193 : CertTree := (.advance 5 7 t86031)
theorem t50193_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,0,9,5,6] [] [] t50193 = true := by
  dsimp only [t50193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86031_ok]
  decide +kernel
def t50192 : CertTree := (.dual 10004 [(263,p 0x5cb4a05a4e2d2626414834618830c2),(176,p 0x5cb4a0524e292622394824418820c2),(965,p 0x1729281e314824418820c2)] [])
theorem t50192_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,9,0,5,6] [] [] t50192 = true := by
  decide +kernel
def t50191 : CertTree := (.conflictDup 4 6 9 11)
theorem t50191_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,8,0,0,5,6] [] [] t50191 = true := by
  decide +kernel
def t50190 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t50190_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,8,0,0,5,6] [] [] t50190 = true := by
  decide +kernel
def t50189 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t50189_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,0,0,5,6] [9] [] t50189 = true := by
  decide +kernel
def t26100 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26100_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,8,7,5,6] [] [] t26100 = true := by
  decide +kernel
def t26099 : CertTree := (.branch false t50222 [(2,t50223),(3,t50224),(4,t50225),(7,t50226)])
theorem t26099_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,0,7,5,6] [] [] t26099 = true := by
  dsimp only [t26099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50222_ok,t50223_ok,t50224_ok,t50225_ok,t50226_ok]
  decide +kernel
def t26098 : CertTree := (.dual 10001 [(1429,p 0x55120e60e728d24318818c2),(1428,p 0x2678e730d1c318818c2)] [])
theorem t26098_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,0,7,5,6] [] [] t26098 = true := by
  decide +kernel
def t26097 : CertTree := (.branch false t50217 [(2,t50218),(4,t50219),(6,t50220),(7,t50221)])
theorem t26097_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,0,7,5,6] [] [] t26097 = true := by
  dsimp only [t26097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50217_ok,t50218_ok,t50219_ok,t50220_ok,t50221_ok]
  decide +kernel
def t26096 : CertTree := (.conflictDup 1 3 9 11)
theorem t26096_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,0,7,5,6] [] [] t26096 = true := by
  decide +kernel
def t26095 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26095_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,0,7,5,6] [8] [] t26095 = true := by
  decide +kernel
def t26094 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26094_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,8,5,6] [] [] t26094 = true := by
  decide +kernel
def t26093 : CertTree := (.dual 10004 [(417,p 0xb96940b49c5a4c45134618830c2),(208,p 0xb96940949c4a4c44d24418820c2),(417,p 0x5ca4a04a4e3cd24418820c2),(416,p 0x52523491c318818c2)] [])
theorem t26093_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,7,0,5,6] [] [] t26093 = true := by
  decide +kernel
def t26092 : CertTree := (.branch false t50212 [(2,t50213),(3,t50214),(6,t50215),(8,t50216)])
theorem t26092_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,7,0,5,6] [] [] t26092 = true := by
  dsimp only [t26092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50212_ok,t50213_ok,t50214_ok,t50215_ok,t50216_ok]
  decide +kernel
def t26091 : CertTree := (.branch false t50207 [(2,t50208),(4,t50209),(6,t50210),(8,t50211)])
theorem t26091_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,7,0,5,6] [] [] t26091 = true := by
  dsimp only [t26091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50207_ok,t50208_ok,t50209_ok,t50210_ok,t50211_ok]
  decide +kernel
def t26090 : CertTree := (.conflictDup 1 3 9 11)
theorem t26090_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,7,0,5,6] [] [] t26090 = true := by
  decide +kernel
def t26089 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26089_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,0,5,6] [8] [] t26089 = true := by
  decide +kernel
def t26088 : CertTree := (.advance 5 7 t50206)
theorem t26088_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,8,5,6] [] [] t26088 = true := by
  dsimp only [t26088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50206_ok]
  decide +kernel
def t26087 : CertTree := (.dual 10002 [(323,p 0xb96940b49c5a4c4d13c618830c2),(322,p 0xb96940a49c524c44f24418820c2),(1290,p 0x52523491c318818c2),(1613,p 0x2108)] [])
theorem t26087_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,8,0,5,6] [] [] t26087 = true := by
  decide +kernel
def t26086 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t26086_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,7,0,0,5,6] [] [] t26086 = true := by
  decide +kernel
def t26085 : CertTree := (.advance 5 7 t50205)
theorem t26085_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,7,0,0,5,6] [] [] t26085 = true := by
  dsimp only [t26085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50205_ok]
  decide +kernel
def t26084 : CertTree := (.conflictDup 1 3 9 11)
theorem t26084_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,7,0,0,5,6] [] [] t26084 = true := by
  decide +kernel
def t26083 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t26083_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,0,5,6] [8] [] t26083 = true := by
  decide +kernel
def t26082 : CertTree := (.dual 10001 [(1429,p 0x55120e60e728d24318818c2),(1428,p 0x2678e730d1c318818c2)] [])
theorem t26082_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,8,5,6] [] [] t26082 = true := by
  decide +kernel
def t26081 : CertTree := (.advance 4 6 t50204)
theorem t26081_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,8,0,5,6] [] [] t26081 = true := by
  dsimp only [t26081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50204_ok]
  decide +kernel
def t26080 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t26080_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,8,0,0,5,6] [] [] t26080 = true := by
  decide +kernel
def t26079 : CertTree := (.dual 12 [(1,p 0xbaea94730839441c834618830c2)] [])
theorem t26079_ok : checkTreeNode 12 85 9 [1,3,0,8,7,2,0,0,0,5,6] [] [] t26079 = true := by
  decide +kernel
def t26078 : CertTree := (.conflictDup 1 3 9 11)
theorem t26078_ok : checkTreeNode 12 85 9 [1,3,8,0,7,2,0,0,0,5,6] [] [] t26078 = true := by
  decide +kernel
def t26077 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t26077_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,0,5,6] [8] [] t26077 = true := by
  decide +kernel
def t26076 : CertTree := (.branch false t50199 [(2,t50200),(4,t50201),(6,t50202),(7,t50203)])
theorem t26076_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,8,5,6] [] [] t26076 = true := by
  dsimp only [t26076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50199_ok,t50200_ok,t50201_ok,t50202_ok,t50203_ok]
  decide +kernel
def t26075 : CertTree := (.branch false t50194 [(2,t50195),(4,t50196),(6,t50197),(8,t50198)])
theorem t26075_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,8,0,5,6] [] [] t26075 = true := by
  dsimp only [t26075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50194_ok,t50195_ok,t50196_ok,t50197_ok,t50198_ok]
  decide +kernel
def t26074 : CertTree := (.branch false t50189 [(2,t50190),(4,t50191),(7,t50192),(8,t50193)])
theorem t26074_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,8,0,0,5,6] [] [] t26074 = true := by
  dsimp only [t26074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50189_ok,t50190_ok,t50191_ok,t50192_ok,t50193_ok]
  decide +kernel
def t26073 : CertTree := (.dual 12 [(1,p 0xbaea94730839441c834618830c2)] [])
theorem t26073_ok : checkTreeNode 12 85 9 [1,3,0,7,8,2,0,0,0,5,6] [] [] t26073 = true := by
  decide +kernel
def t26072 : CertTree := (.conflictDup 1 3 9 11)
theorem t26072_ok : checkTreeNode 12 85 9 [1,3,8,7,0,2,0,0,0,5,6] [] [] t26072 = true := by
  decide +kernel
def t26071 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26071_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,0,5,6] [8] [] t26071 = true := by
  decide +kernel
def t26070 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26070_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,8,6,5,7] [] [] t26070 = true := by
  decide +kernel
def t26069 : CertTree := (.dual 10002 [(1429,p 0x54941c420c3cd24418820c2),(1428,p 0x842069218c6)] [])
theorem t26069_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,0,6,5,7] [] [] t26069 = true := by
  decide +kernel
def t26068 : CertTree := (.dual 10001 [(1429,p 0x55120e60e728d24318818c2),(1428,p 0x2678e730d1c318818c2)] [])
theorem t26068_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,0,6,5,7] [] [] t26068 = true := by
  decide +kernel
def t26067 : CertTree := (.dual 9996 [(333,p 0x5d72ce626414834618830c2),(1000,p 0x55120e61e314824418820c2)] [])
theorem t26067_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,0,6,5,7] [] [] t26067 = true := by
  decide +kernel
def t26066 : CertTree := (.conflictDup 0 3 9 11)
theorem t26066_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,0,6,5,7] [] [] t26066 = true := by
  decide +kernel
def t26065 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26065_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,0,6,5,7] [8] [] t26065 = true := by
  decide +kernel
def t12851 : CertTree := (.branch false t26095 [(2,t26096),(3,t26097),(4,t26098),(6,t26099),(7,t26100)])
theorem t12851_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,7,5,6] [] [] t12851 = true := by
  dsimp only [t12851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26095_ok,t26096_ok,t26097_ok,t26098_ok,t26099_ok,t26100_ok]
  decide +kernel
def t12850 : CertTree := (.branch false t26089 [(2,t26090),(3,t26091),(4,t26092),(6,t26093),(8,t26094)])
theorem t12850_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,7,0,5,6] [] [] t12850 = true := by
  dsimp only [t12850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26089_ok,t26090_ok,t26091_ok,t26092_ok,t26093_ok,t26094_ok]
  decide +kernel
def t12849 : CertTree := (.branch false t26083 [(2,t26084),(3,t26085),(4,t26086),(7,t26087),(8,t26088)])
theorem t12849_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,0,0,5,6] [] [] t12849 = true := by
  dsimp only [t12849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26083_ok,t26084_ok,t26085_ok,t26086_ok,t26087_ok,t26088_ok]
  decide +kernel
def t12848 : CertTree := (.branch false t26077 [(2,t26078),(3,t26079),(6,t26080),(7,t26081),(8,t26082)])
theorem t12848_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,0,0,5,6] [] [] t12848 = true := by
  dsimp only [t12848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26077_ok,t26078_ok,t26079_ok,t26080_ok,t26081_ok,t26082_ok]
  decide +kernel
def t12847 : CertTree := (.branch false t26071 [(2,t26072),(4,t26073),(6,t26074),(7,t26075),(8,t26076)])
theorem t12847_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,0,0,5,6] [] [] t12847 = true := by
  dsimp only [t12847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26071_ok,t26072_ok,t26073_ok,t26074_ok,t26075_ok,t26076_ok]
  decide +kernel
def t12846 : CertTree := (.conflictDup 0 3 9 11)
theorem t12846_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,0,0,5,6] [] [] t12846 = true := by
  decide +kernel
def t12845 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t12845_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,0,5,6] [7] [] t12845 = true := by
  decide +kernel
def t12844 : CertTree := (.branch false t26065 [(2,t26066),(3,t26067),(4,t26068),(6,t26069),(7,t26070)])
theorem t12844_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,6,5,7] [] [] t12844 = true := by
  dsimp only [t12844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26065_ok,t26066_ok,t26067_ok,t26068_ok,t26069_ok,t26070_ok]
  decide +kernel
def t12843 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t12843_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,7,6,5,0] [] [] t12843 = true := by
  decide +kernel
def t12842 : CertTree := (.dual 10000 [(1333,p 0x5cb5a85ad254941c420c3cd24418820c2),(667,p 0x2e5ad42d6926420e3cb1c318818c2),(667,p 0x172d6a162108)] [])
theorem t12842_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,0,6,5,0] [] [] t12842 = true := by
  decide +kernel
def t12841 : CertTree := (.dual 5 [(1,p 0x5cb5a85ad255120e60e728d24418818c2),(2,p 0x5ad6)] [])
theorem t12841_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,0,6,5,0] [] [] t12841 = true := by
  decide +kernel
def t12840 : CertTree := (.dual 9997 [(333,p 0x5cb5a85ad25d728e622394834618830c2),(667,p 0x5cb5a85ad25d320e61e314824418820c2),(333,p 0x5cb5a85ad25511ce61e314824418820c2),(667,p 0x16b58739c294a)] [])
theorem t12840_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,0,6,5,0] [] [] t12840 = true := by
  decide +kernel
def t12839 : CertTree := (.conflictDup 0 3 8 10)
theorem t12839_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,0,6,5,0] [] [] t12839 = true := by
  decide +kernel
def t12838 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae49cc44f34518828c2),(1,p 0xb96b50b5a4ba641cc3cd2c418820c2),(2,p 0xb96b50b5a4ba241cc3cd24418820c2),(3,p 0xb96b50b5a48a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t12838_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,6,5,0] [7] [] t12838 = true := by
  decide +kernel
def t5596 : CertTree := (.branch false t12845 [(2,t12846),(3,t12847),(4,t12848),(6,t12849),(7,t12850),(8,t12851)])
theorem t5596_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,0,5,6] [] [] t5596 = true := by
  dsimp only [t5596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12845_ok,t12846_ok,t12847_ok,t12848_ok,t12849_ok,t12850_ok,t12851_ok]
  decide +kernel
def t5595 : CertTree := (.branch false t12838 [(2,t12839),(3,t12840),(4,t12841),(6,t12842),(7,t12843),(10,t12844)])
theorem t5595_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,6,5,0] [] [] t5595 = true := by
  dsimp only [t5595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12838_ok,t12839_ok,t12840_ok,t12841_ok,t12842_ok,t12843_ok,t12844_ok]
  decide +kernel
def t5594 : CertTree := (.dual 9999 [(196,p 0xb96b5172d282e51cc4cf34618830c2),(196,p 0xb96b5172d282a51cc44f34618830c2),(392,p 0xb96b5172d282641cc44d24418820c2),(392,p 0xb96b5172d282241cc3cd24418820c2),(197,p 0xb96b51525282239cc3491c318818c2)] [])
theorem t5594_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,6,0,5,0] [] [] t5594 = true := by
  decide +kernel
def t5593 : CertTree := (.dual 9998 [(333,p 0xb96b5175cb41c5a0c4d13c718838c2),(667,p 0xb96b51754941c4a0c3cd24418820c2),(333,p 0x172d6a2a42103491c318818c2),(334,p 0xb5ac4a52)] [])
theorem t5593_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,6,0,0,5,0] [] [] t5593 = true := by
  decide +kernel
def t5592 : CertTree := (.dual 10003 [(417,p 0xb96b5175d728e614728f34618830c2),(250,p 0xb96b5175d524e610728f34618830c2),(333,p 0xb96b5175511ce60e728d1c318818c2),(333,p 0x172d6a2a88e73891c318818c2)] [])
theorem t5592_ok : checkTreeNode 12 85 7 [1,3,0,0,6,2,0,0,0,5,0] [] [] t5592 = true := by
  decide +kernel
def t5591 : CertTree := (.dual 9997 [(250,p 0xb96b5175d728e622414834618830c2),(83,p 0xb96b5175d524e61e394834618830c2),(500,p 0xb96b5175d320e61e394824418820c2),(500,p 0xb96b51755120e61e314824418820c2)] [])
theorem t5591_ok : checkTreeNode 12 85 7 [1,3,0,6,0,2,0,0,0,5,0] [] [] t5591 = true := by
  decide +kernel
def t5590 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0xb96b51544f1ce61a2108),(1,p 0xb96b5111ce7162108)] [])
theorem t5590_ok : checkTreeNode 12 85 7 [1,3,6,0,0,2,0,0,0,5,0] [] [] t5590 = true := by
  decide +kernel
def t5589 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t5589_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,0,5,0] [6] [] t5589 = true := by
  decide +kernel
def t2120 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t2120_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,0,3,4] [5] [] t2120 = true := by
  decide +kernel
def t2019 : CertTree := (.branch false t5589 [(2,t5590),(3,t5591),(4,t5592),(6,t5593),(7,t5594),(8,t5595),(10,t5596)])
theorem t2019_ok : checkTreeNode 12 85 6 [1,3,0,0,0,2,0,0,0,5,0] [] [] t2019 = true := by
  dsimp only [t2019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5589_ok,t5590_ok,t5591_ok,t5592_ok,t5593_ok,t5594_ok,t5595_ok,t5596_ok]
  decide +kernel
end Pure12L85
