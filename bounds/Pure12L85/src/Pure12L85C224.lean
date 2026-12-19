import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189942 : CertTree := (.conflictDup 4 7 7 10)
theorem t189942_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,13,2,8,6] [] [] t189942 = true := by
  decide +kernel
def t189941 : CertTree := (.conflictDup 1 3 8 11)
theorem t189941_ok : checkTreeNode 12 85 14 [1,3,13,9,11,7,5,0,2,8,6] [] [] t189941 = true := by
  decide +kernel
def t189940 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189940_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,0,2,8,6] [13] [] t189940 = true := by
  decide +kernel
def t163913 : CertTree := (.conflictDup 4 6 6 9)
theorem t163913_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,5,12,2,7,6] [] [] t163913 = true := by
  decide +kernel
def t163912 : CertTree := (.conflictDup 1 3 8 11)
theorem t163912_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,5,0,2,7,6] [] [] t163912 = true := by
  decide +kernel
def t163911 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163911_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,5,0,2,7,6] [12] [] t163911 = true := by
  decide +kernel
def t163910 : CertTree := (.branch false t189940 [(2,t189941),(7,t189942)])
theorem t163910_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,5,0,2,8,6] [] [] t163910 = true := by
  dsimp only [t163910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189940_ok,t189941_ok,t189942_ok]
  decide +kernel
def t126432 : CertTree := (.conflictDup 7 9 9 11)
theorem t126432_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,5,11,2,7,6] [] [] t126432 = true := by
  decide +kernel
def t126431 : CertTree := (.branch false t163911 [(2,t163912),(7,t163913)])
theorem t126431_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,5,0,2,7,6] [] [] t126431 = true := by
  dsimp only [t126431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163911_ok,t163912_ok,t163913_ok]
  decide +kernel
def t126430 : CertTree := (.conflictDup 0 3 8 11)
theorem t126430_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,5,0,2,7,6] [] [] t126430 = true := by
  decide +kernel
def t126429 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126429_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,5,0,2,7,6] [11] [] t126429 = true := by
  decide +kernel
def t126428 : CertTree := (.conflictDup 6 8 8 11)
theorem t126428_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,11,2,8,6] [] [] t126428 = true := by
  decide +kernel
def t126427 : CertTree := (.advance 5 7 t163910)
theorem t126427_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,5,0,2,8,6] [] [] t126427 = true := by
  dsimp only [t126427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163910_ok]
  decide +kernel
def t126426 : CertTree := (.conflictDup 1 3 9 11)
theorem t126426_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,5,0,2,8,6] [] [] t126426 = true := by
  decide +kernel
def t126425 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126425_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,0,2,8,6] [11] [] t126425 = true := by
  decide +kernel
def t126424 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126424_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,11,2,8,6] [] [] t126424 = true := by
  decide +kernel
def t126423 : CertTree := (.conflictDup 4 6 8 11)
theorem t126423_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,0,2,8,6] [] [] t126423 = true := by
  decide +kernel
def t126422 : CertTree := (.conflictDup 1 3 9 11)
theorem t126422_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,0,2,8,6] [] [] t126422 = true := by
  decide +kernel
def t126421 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126421_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,0,2,8,6] [11] [] t126421 = true := by
  decide +kernel
def t89320 : CertTree := (.conflictDup 6 8 8 11)
theorem t89320_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,10,2,7,6] [] [] t89320 = true := by
  decide +kernel
def t89319 : CertTree := (.conflictDup 5 7 8 11)
theorem t89319_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,5,0,2,7,6] [] [] t89319 = true := by
  decide +kernel
def t89318 : CertTree := (.branch false t126429 [(2,t126430),(5,t126431),(7,t126432)])
theorem t89318_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,5,0,2,7,6] [] [] t89318 = true := by
  dsimp only [t89318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126429_ok,t126430_ok,t126431_ok,t126432_ok]
  decide +kernel
def t89317 : CertTree := (.conflictDup 1 3 9 11)
theorem t89317_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,5,0,2,7,6] [] [] t89317 = true := by
  decide +kernel
def t89316 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89316_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,0,2,7,6] [10] [] t89316 = true := by
  decide +kernel
def t89315 : CertTree := (.branch false t126425 [(2,t126426),(4,t126427),(7,t126428)])
theorem t89315_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,2,8,6] [] [] t89315 = true := by
  dsimp only [t89315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126425_ok,t126426_ok,t126427_ok,t126428_ok]
  decide +kernel
def t89314 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89314_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,10,2,7,6] [] [] t89314 = true := by
  decide +kernel
def t89313 : CertTree := (.conflictDup 5 7 8 11)
theorem t89313_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,0,2,7,6] [] [] t89313 = true := by
  decide +kernel
def t89312 : CertTree := (.conflictDup 4 6 8 11)
theorem t89312_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,0,2,7,6] [] [] t89312 = true := by
  decide +kernel
def t89311 : CertTree := (.conflictDup 1 3 9 11)
theorem t89311_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,0,2,7,6] [] [] t89311 = true := by
  decide +kernel
def t89310 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t89310_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,0,2,7,6] [10] [] t89310 = true := by
  decide +kernel
def t89309 : CertTree := (.branch false t126421 [(2,t126422),(4,t126423),(7,t126424)])
theorem t89309_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,2,8,6] [] [] t89309 = true := by
  dsimp only [t89309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126421_ok,t126422_ok,t126423_ok,t126424_ok]
  decide +kernel
def t53290 : CertTree := (.branch false t89316 [(2,t89317),(3,t89318),(5,t89319),(7,t89320)])
theorem t53290_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,5,0,2,7,6] [] [] t53290 = true := by
  dsimp only [t53290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89316_ok,t89317_ok,t89318_ok,t89319_ok,t89320_ok]
  decide +kernel
def t53289 : CertTree := (.conflictDup 6 8 9 11)
theorem t53289_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,9,2,8,6] [] [] t53289 = true := by
  decide +kernel
def t53288 : CertTree := (.conflictDup 4 6 8 11)
theorem t53288_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,5,0,2,8,6] [] [] t53288 = true := by
  decide +kernel
def t53287 : CertTree := (.advance 8 10 t89315)
theorem t53287_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,5,0,2,8,6] [] [] t53287 = true := by
  dsimp only [t53287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89315_ok]
  decide +kernel
def t53286 : CertTree := (.conflictDup 1 3 5 7)
theorem t53286_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,5,0,2,8,6] [] [] t53286 = true := by
  decide +kernel
def t53285 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t53285_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,2,8,6] [9] [] t53285 = true := by
  decide +kernel
def t53284 : CertTree := (.conflictDup 4 6 9 11)
theorem t53284_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,0,2,9,6] [] [] t53284 = true := by
  decide +kernel
def t53283 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53283_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,9,2,0,6] [] [] t53283 = true := by
  decide +kernel
def t53282 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53282_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,5,0,2,0,6] [] [] t53282 = true := by
  decide +kernel
def t53281 : CertTree := (.conflictDup 1 3 5 7)
theorem t53281_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,5,0,2,0,6] [] [] t53281 = true := by
  decide +kernel
def t53280 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53280_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,0,2,0,6] [9] [] t53280 = true := by
  decide +kernel
def t53279 : CertTree := (.conflictDup 6 8 9 11)
theorem t53279_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,9,2,8,6] [] [] t53279 = true := by
  decide +kernel
def t53278 : CertTree := (.conflictDup 5 7 9 11)
theorem t53278_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,0,2,8,6] [] [] t53278 = true := by
  decide +kernel
def t53277 : CertTree := (.conflictDup 3 5 8 11)
theorem t53277_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,0,2,8,6] [] [] t53277 = true := by
  decide +kernel
def t53276 : CertTree := (.dual 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] [])
theorem t53276_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,0,2,8,6] [] [] t53276 = true := by
  decide +kernel
def t53275 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53275_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,2,8,6] [9] [] t53275 = true := by
  decide +kernel
def t53274 : CertTree := (.conflictDup 4 6 9 11)
theorem t53274_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,0,2,9,6] [] [] t53274 = true := by
  decide +kernel
def t53273 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53273_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,9,2,0,6] [] [] t53273 = true := by
  decide +kernel
def t53272 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53272_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,5,0,2,0,6] [] [] t53272 = true := by
  decide +kernel
def t53271 : CertTree := (.conflictDup 0 3 5 7)
theorem t53271_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,5,0,2,0,6] [] [] t53271 = true := by
  decide +kernel
def t53270 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53270_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,0,2,0,6] [9] [] t53270 = true := by
  decide +kernel
def t53269 : CertTree := (.branch false t89310 [(2,t89311),(4,t89312),(6,t89313),(7,t89314)])
theorem t53269_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,0,2,7,6] [] [] t53269 = true := by
  dsimp only [t53269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89310_ok,t89311_ok,t89312_ok,t89313_ok,t89314_ok]
  decide +kernel
def t53268 : CertTree := (.conflictDup 6 8 8 11)
theorem t53268_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,9,2,8,6] [] [] t53268 = true := by
  decide +kernel
def t53267 : CertTree := (.conflictDup 4 6 9 11)
theorem t53267_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,7,0,2,8,6] [] [] t53267 = true := by
  decide +kernel
def t53266 : CertTree := (.advance 8 10 t89309)
theorem t53266_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,7,0,2,8,6] [] [] t53266 = true := by
  dsimp only [t53266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89309_ok]
  decide +kernel
def t53265 : CertTree := (.conflictDup 1 3 5 7)
theorem t53265_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,7,0,2,8,6] [] [] t53265 = true := by
  decide +kernel
def t53264 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t53264_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,2,8,6] [9] [] t53264 = true := by
  decide +kernel
def t53263 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53263_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,9,2,8,6] [] [] t53263 = true := by
  decide +kernel
def t53262 : CertTree := (.conflictDup 5 7 9 11)
theorem t53262_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,0,2,8,6] [] [] t53262 = true := by
  decide +kernel
def t53261 : CertTree := (.conflictDup 4 6 9 11)
theorem t53261_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,0,2,8,6] [] [] t53261 = true := by
  decide +kernel
def t53260 : CertTree := (.conflictDup 2 4 8 11)
theorem t53260_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,0,2,8,6] [] [] t53260 = true := by
  decide +kernel
def t53259 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53259_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,2,8,6] [9] [] t53259 = true := by
  decide +kernel
def t28292 : CertTree := (.conflictDup 6 8 9 11)
theorem t28292_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,8,2,7,6] [] [] t28292 = true := by
  decide +kernel
def t28291 : CertTree := (.conflictDup 5 7 9 11)
theorem t28291_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,5,0,2,7,6] [] [] t28291 = true := by
  decide +kernel
def t28290 : CertTree := (.advance 8 10 t53290)
theorem t28290_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,5,0,2,7,6] [] [] t28290 = true := by
  dsimp only [t28290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53290_ok]
  decide +kernel
def t28289 : CertTree := (.dual 10002 [(294,p 0x5cb41c99e39482c518828c2),(294,p 0x5ca41c99e39482c418820c2),(883,p 0x54941c79e294824418820c2),(1764,p 0x1a294a)] [])
theorem t28289_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,5,0,2,7,6] [] [] t28289 = true := by
  decide +kernel
def t28288 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t28288_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,5,0,2,7,6] [] [] t28288 = true := by
  decide +kernel
def t28287 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t28287_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,0,2,7,6] [8] [] t28287 = true := by
  decide +kernel
def t28286 : CertTree := (.branch false t53285 [(2,t53286),(3,t53287),(4,t53288),(7,t53289)])
theorem t28286_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,2,8,6] [] [] t28286 = true := by
  dsimp only [t28286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53285_ok,t53286_ok,t53287_ok,t53288_ok,t53289_ok]
  decide +kernel
def t28285 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28285_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,8,2,0,6] [] [] t28285 = true := by
  decide +kernel
def t28284 : CertTree := (.branch false t53280 [(2,t53281),(3,t53282),(7,t53283),(9,t53284)])
theorem t28284_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,5,0,2,0,6] [] [] t28284 = true := by
  dsimp only [t28284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53280_ok,t53281_ok,t53282_ok,t53283_ok,t53284_ok]
  decide +kernel
def t28283 : CertTree := (.dual 13 [(1,p 0x172d492a4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t28283_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,5,0,2,0,6] [] [] t28283 = true := by
  decide +kernel
def t28282 : CertTree := (.conflictDup 0 3 5 7)
theorem t28282_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,5,0,2,0,6] [] [] t28282 = true := by
  decide +kernel
def t28281 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28281_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,2,0,6] [8] [] t28281 = true := by
  decide +kernel
def t28280 : CertTree := (.branch false t53275 [(2,t53276),(3,t53277),(5,t53278),(7,t53279)])
theorem t28280_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,2,8,6] [] [] t28280 = true := by
  dsimp only [t28280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53275_ok,t53276_ok,t53277_ok,t53278_ok,t53279_ok]
  decide +kernel
def t28279 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28279_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,8,2,0,6] [] [] t28279 = true := by
  decide +kernel
def t28278 : CertTree := (.branch false t53270 [(2,t53271),(3,t53272),(7,t53273),(9,t53274)])
theorem t28278_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,5,0,2,0,6] [] [] t28278 = true := by
  dsimp only [t28278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53270_ok,t53271_ok,t53272_ok,t53273_ok,t53274_ok]
  decide +kernel
def t28277 : CertTree := (.dual 10001 [(811,p 0x172d492e5a0e4c8314398834518828c2),(270,p 0x172d49264a0e3c731439882c418820c2),(270,p 0xa528318c)] [])
theorem t28277_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,5,0,2,0,6] [] [] t28277 = true := by
  decide +kernel
def t28276 : CertTree := (.dual 9998 [(263,p 0x172d492a4a0e3c731478a41852082902),(263,p 0x172d492a4a0e3c731458841842082102),(263,p 0x172d49264a0e3c731458841842082102),(1579,p 0x5cb524992838f1cc5162106)] [])
theorem t28276_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,5,0,2,0,6] [] [] t28276 = true := by
  decide +kernel
def t28275 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28275_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,2,0,6] [8] [] t28275 = true := by
  decide +kernel
def t28274 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t28274_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,8,2,7,6] [] [] t28274 = true := by
  decide +kernel
def t28273 : CertTree := (.conflictDup 5 7 9 11)
theorem t28273_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,0,2,7,6] [] [] t28273 = true := by
  decide +kernel
def t28272 : CertTree := (.conflictDup 4 6 9 11)
theorem t28272_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,0,2,7,6] [] [] t28272 = true := by
  decide +kernel
def t28271 : CertTree := (.advance 8 10 t53269)
theorem t28271_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,0,2,7,6] [] [] t28271 = true := by
  dsimp only [t28271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53269_ok]
  decide +kernel
def t28270 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t28270_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,0,2,7,6] [] [] t28270 = true := by
  decide +kernel
def t28269 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t28269_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,0,2,7,6] [8] [] t28269 = true := by
  decide +kernel
def t28268 : CertTree := (.branch false t53264 [(2,t53265),(3,t53266),(4,t53267),(7,t53268)])
theorem t28268_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,2,8,6] [] [] t28268 = true := by
  dsimp only [t28268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53264_ok,t53265_ok,t53266_ok,t53267_ok,t53268_ok]
  decide +kernel
def t28267 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28267_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,8,2,0,6] [] [] t28267 = true := by
  decide +kernel
def t28266 : CertTree := (.dual 9998 [(526,p 0x172d492e5a0e2d0612828f34618830c2),(527,p 0x5cb524990838d24318818c2),(526,p 0x172d4912840b1c318818c2)] [])
theorem t28266_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,7,0,2,0,6] [] [] t28266 = true := by
  decide +kernel
def t28265 : CertTree := (.dual 13 [(1,p 0x172d492a4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t28265_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,7,0,2,0,6] [] [] t28265 = true := by
  decide +kernel
def t28264 : CertTree := (.conflictDup 0 3 5 7)
theorem t28264_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,7,0,2,0,6] [] [] t28264 = true := by
  decide +kernel
def t28263 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28263_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,2,0,6] [8] [] t28263 = true := by
  decide +kernel
def t28262 : CertTree := (.branch false t53259 [(2,t53260),(4,t53261),(6,t53262),(7,t53263)])
theorem t28262_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,2,8,6] [] [] t28262 = true := by
  dsimp only [t28262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53259_ok,t53260_ok,t53261_ok,t53262_ok,t53263_ok]
  decide +kernel
def t28261 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28261_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,8,2,0,6] [] [] t28261 = true := by
  decide +kernel
def t28260 : CertTree := (.dual 13 [(1,p 0x172d492a4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t28260_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,8,0,2,0,6] [] [] t28260 = true := by
  decide +kernel
def t28259 : CertTree := (.dual 10003 [(667,p 0x172d492eb94730939439c834618830c2),(666,p 0x5cb52499e39cc1c318818c2)] [])
theorem t28259_ok : checkTreeNode 12 85 9 [1,3,0,7,8,5,0,0,2,0,6] [] [] t28259 = true := by
  decide +kernel
def t28258 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t28258_ok : checkTreeNode 12 85 9 [1,3,8,7,0,5,0,0,2,0,6] [] [] t28258 = true := by
  decide +kernel
def t28257 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28257_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,2,0,6] [8] [] t28257 = true := by
  decide +kernel
def t14281 : CertTree := (.branch false t28287 [(2,t28288),(3,t28289),(4,t28290),(5,t28291),(7,t28292)])
theorem t14281_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,2,7,6] [] [] t14281 = true := by
  dsimp only [t14281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28287_ok,t28288_ok,t28289_ok,t28290_ok,t28291_ok,t28292_ok]
  decide +kernel
def t14280 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t14280_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,7,2,0,6] [] [] t14280 = true := by
  decide +kernel
def t14279 : CertTree := (.branch false t28281 [(2,t28282),(3,t28283),(4,t28284),(7,t28285),(9,t28286)])
theorem t14279_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,5,0,2,0,6] [] [] t14279 = true := by
  dsimp only [t14279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28281_ok,t28282_ok,t28283_ok,t28284_ok,t28285_ok,t28286_ok]
  decide +kernel
def t14278 : CertTree := (.branch false t28275 [(2,t28276),(3,t28277),(5,t28278),(7,t28279),(9,t28280)])
theorem t14278_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,5,0,2,0,6] [] [] t14278 = true := by
  dsimp only [t14278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28275_ok,t28276_ok,t28277_ok,t28278_ok,t28279_ok,t28280_ok]
  decide +kernel
def t14277 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t14277_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,5,0,2,0,6] [] [] t14277 = true := by
  decide +kernel
def t14276 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t14276_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,5,0,2,0,6] [] [] t14276 = true := by
  decide +kernel
def t14275 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t14275_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,2,0,6] [7] [] t14275 = true := by
  decide +kernel
def t14274 : CertTree := (.branch false t28269 [(2,t28270),(3,t28271),(4,t28272),(6,t28273),(7,t28274)])
theorem t14274_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,2,7,6] [] [] t14274 = true := by
  dsimp only [t14274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28269_ok,t28270_ok,t28271_ok,t28272_ok,t28273_ok,t28274_ok]
  decide +kernel
def t14273 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d2c418820c2),(833,p 0x2e5a922d482641cc34d24418820c2),(278,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t14273_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,7,2,0,6] [] [] t14273 = true := by
  decide +kernel
def t14272 : CertTree := (.branch false t28263 [(2,t28264),(3,t28265),(4,t28266),(7,t28267),(9,t28268)])
theorem t14272_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,0,2,0,6] [] [] t14272 = true := by
  dsimp only [t14272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28263_ok,t28264_ok,t28265_ok,t28266_ok,t28267_ok,t28268_ok]
  decide +kernel
def t14271 : CertTree := (.dual 10003 [(667,p 0x2e5a925d728e612728f34618830c2),(666,p 0x172d492678e730b1c318818c2)] [])
theorem t14271_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,0,2,0,6] [] [] t14271 = true := by
  decide +kernel
def t14270 : CertTree := (.branch false t28257 [(2,t28258),(4,t28259),(6,t28260),(7,t28261),(9,t28262)])
theorem t14270_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,0,2,0,6] [] [] t14270 = true := by
  dsimp only [t14270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28257_ok,t28258_ok,t28259_ok,t28260_ok,t28261_ok,t28262_ok]
  decide +kernel
def t14269 : CertTree := (.dual 10000 [(270,p 0x2e5a925d728e62678e41862083102),(271,p 0x2e5a925d324e61e68c41842082102),(270,p 0x2e5a9255324e61e68a41842082102),(946,p 0xb96a4933c73986922106),(270,p 0x2e52924cf1ce61a2108)] [])
theorem t14269_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,0,2,0,6] [] [] t14269 = true := by
  decide +kernel
def t14268 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14268_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,2,0,6] [7] [] t14268 = true := by
  decide +kernel
def t6586 : CertTree := (.branch false t14275 [(2,t14276),(3,t14277),(4,t14278),(5,t14279),(7,t14280),(9,t14281)])
theorem t6586_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,2,0,6] [] [] t6586 = true := by
  dsimp only [t6586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14275_ok,t14276_ok,t14277_ok,t14278_ok,t14279_ok,t14280_ok,t14281_ok]
  decide +kernel
def t6585 : CertTree := (.dual 10000 [(1333,p 0xb96b50b5a4a92838f3cb24418820c2),(667,p 0xb96b50b5a4a92838f3cb1c318818c2),(2000,p 0xb5ac6962108)] [])
theorem t6585_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,2,6,0] [] [] t6585 = true := by
  decide +kernel
def t6584 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t6584_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,6,2,0,0] [] [] t6584 = true := by
  decide +kernel
def t6583 : CertTree := (.dual 9999 [(108,p 0xbae5a925cb41c5a0c4cf3c618830c2),(215,p 0xbae5a925cb41c520c4cf3c618830c2),(107,p 0xbae5a925cb41c520c4cf34618830c2),(645,p 0xbae5a9254941c420c3cd24418820c2),(215,p 0x175cb5244a103491c318818c2),(1936,p 0x2e5294)] [])
theorem t6583_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,5,0,2,0,0] [] [] t6583 = true := by
  decide +kernel
def t6582 : CertTree := (.dual 10000 [(833,p 0xbae5a925ca41c98e628f2c518828c2),(278,p 0xbae5a9254941c78e628b1c318818c2),(556,p 0x2eb96a48942078e628b1c318818c2),(555,p 0x2e5294)] [])
theorem t6582_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,5,0,2,0,0] [] [] t6582 = true := by
  decide +kernel
def t6581 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t6581_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,5,0,2,0,0] [] [] t6581 = true := by
  decide +kernel
def t6580 : CertTree := (.dual 5 [(1,p 0xbae5a924c941c89e58841842082102)] [])
theorem t6580_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,5,0,2,0,0] [] [] t6580 = true := by
  decide +kernel
def t6579 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t6579_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,2,0,0] [6] [] t6579 = true := by
  decide +kernel
def t6578 : CertTree := (.branch false t14268 [(2,t14269),(3,t14270),(4,t14271),(6,t14272),(7,t14273),(9,t14274)])
theorem t6578_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,2,0,6] [] [] t6578 = true := by
  dsimp only [t6578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14268_ok,t14269_ok,t14270_ok,t14271_ok,t14272_ok,t14273_ok,t14274_ok]
  decide +kernel
def t6577 : CertTree := (.dual 10000 [(769,p 0xb96b50b5a4baa49cc3cf2c418820c2),(1539,p 0xb96b50b5a499e39cc34b1c318818c2)] [])
theorem t6577_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,2,6,0] [] [] t6577 = true := by
  decide +kernel
def t6576 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e49cc44f34518828c2),(1,p 0xbae5a922d482641cc3cd2c418820c2),(2,p 0xbae5a922d482241cc3cd24418820c2),(3,p 0x5d72d492239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t6576_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,6,2,0,0] [] [] t6576 = true := by
  decide +kernel
def t6575 : CertTree := (.dual 9999 [(108,p 0xbae5a925cb41c5a0c4cf3c618830c2),(215,p 0xbae5a925cb41c520c4cf3c618830c2),(107,p 0xbae5a925cb41c520c4cf34618830c2),(645,p 0xbae5a9254941c420c3cd24418820c2),(215,p 0x175cb5244a103491c318818c2),(1936,p 0x2e5294)] [])
theorem t6575_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,6,0,2,0,0] [] [] t6575 = true := by
  decide +kernel
def t6574 : CertTree := (.dual 9998 [(769,p 0xbae5a925d724e610728f34518828c2),(769,p 0x5d72d492678e730b1c318818c2),(770,p 0x2e5294)] [])
theorem t6574_ok : checkTreeNode 12 85 7 [1,3,0,0,6,5,0,0,2,0,0] [] [] t6574 = true := by
  decide +kernel
def t6573 : CertTree := (.dual 10001 [(323,p 0xbae5a925d728e626394834618830c2),(322,p 0xbae5a925d324e61e39482c418820c2),(645,p 0xbae5a925531ce61e314824418820c2)] [])
theorem t6573_ok : checkTreeNode 12 85 7 [1,3,0,6,0,5,0,0,2,0,0] [] [] t6573 = true := by
  decide +kernel
def t6572 : CertTree := (.dual 10003 [(311,p 0xbae5a925d724e62278c41852082902),(75,p 0xbae5a925d520e61e68a41842082102),(634,p 0xbae5a925d320e61e68a41842082102),(75,p 0xbae5a925d31ce61e58a41842082102),(37,p 0xbae5a924d31ce61e58a41842082102),(74,p 0x2eb96a4934c73987962906),(249,p 0x2eb96a4933c73987922106),(75,p 0x2eb96a4933c73986922106),(174,p 0xbae5a923c7398314a),(75,p 0x2eb96a48739c314a),(3221,p 0x5ad6)] [])
theorem t6572_ok : checkTreeNode 12 85 7 [1,3,6,0,0,5,0,0,2,0,0] [] [] t6572 = true := by
  decide +kernel
def t6571 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t6571_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,2,0,0] [6] [] t6571 = true := by
  decide +kernel
def t2514 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2514_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,2,0,4] [5] [] t2514 = true := by
  decide +kernel
def t2471 : CertTree := (.dual 10001 [(714,p 0x172d6a16b4974d13cd2c418820c2),(715,p 0x172d6a16b4954cf34b24318818c2),(714,p 0x172d6a16b4933cf34b1c318818c2),(714,p 0x2e5ad42d691e6962108),(714,p 0x2d6b1e6962108)] [])
theorem t2471_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,2,5,0] [] [] t2471 = true := by
  decide +kernel
def t2470 : CertTree := (.dual 10000 [(833,p 0x175cb5245a9055144d2c518828c2),(417,p 0x175cb5245a9055144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t2470_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,5,2,0,0] [] [] t2470 = true := by
  decide +kernel
def t2469 : CertTree := (.branch false t6579 [(2,t6580),(3,t6581),(4,t6582),(5,t6583),(7,t6584),(9,t6585),(10,t6586)])
theorem t2469_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,5,0,2,0,0] [] [] t2469 = true := by
  dsimp only [t2469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6579_ok,t6580_ok,t6581_ok,t6582_ok,t6583_ok,t6584_ok,t6585_ok,t6586_ok]
  decide +kernel
def t2468 : CertTree := (.branch false t6571 [(2,t6572),(3,t6573),(4,t6574),(6,t6575),(7,t6576),(9,t6577),(10,t6578)])
theorem t2468_ok : checkTreeNode 12 85 6 [1,3,0,0,0,5,0,0,2,0,0] [] [] t2468 = true := by
  dsimp only [t2468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6571_ok,t6572_ok,t6573_ok,t6574_ok,t6575_ok,t6576_ok,t6577_ok,t6578_ok]
  decide +kernel
end Pure12L85
