import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202364 : CertTree := (.conflictDup 3 5 8 11)
theorem t202364_ok : checkTreeNode 12 85 15 [1,6,0,4,14,2,9,12,10,3,5] [] [] t202364 = true := by
  decide +kernel
def t202363 : CertTree := (.conflictDup 2 4 8 11)
theorem t202363_ok : checkTreeNode 12 85 15 [1,6,14,4,0,2,9,12,10,3,5] [] [] t202363 = true := by
  decide +kernel
def t202362 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202362_ok : checkTreeNode 12 85 15 [1,6,0,4,0,2,9,12,10,3,5] [14] [] t202362 = true := by
  decide +kernel
def t188484 : CertTree := (.branch false t202362 [(2,t202363),(4,t202364)])
theorem t188484_ok : checkTreeNode 12 85 14 [1,6,0,4,0,2,9,12,10,3,5] [] [] t188484 = true := by
  dsimp only [t188484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202362_ok,t202363_ok,t202364_ok]
  decide +kernel
def t188483 : CertTree := (.conflictDup 4 6 8 10)
theorem t188483_ok : checkTreeNode 12 85 14 [1,6,0,4,13,2,9,10,12,3,5] [] [] t188483 = true := by
  decide +kernel
def t188482 : CertTree := (.conflictDup 0 3 8 11)
theorem t188482_ok : checkTreeNode 12 85 14 [1,6,13,4,0,2,9,10,12,3,5] [] [] t188482 = true := by
  decide +kernel
def t188481 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188481_ok : checkTreeNode 12 85 14 [1,6,0,4,0,2,9,10,12,3,5] [13] [] t188481 = true := by
  decide +kernel
def t161544 : CertTree := (.advance 8 10 t188484)
theorem t161544_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,12,10,3,5] [] [] t161544 = true := by
  dsimp only [t161544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188484_ok]
  decide +kernel
def t161543 : CertTree := (.conflictDup 3 6 8 11)
theorem t161543_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,9,0,10,3,5] [] [] t161543 = true := by
  decide +kernel
def t161542 : CertTree := (.conflictDup 1 3 8 11)
theorem t161542_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,9,0,10,3,5] [] [] t161542 = true := by
  decide +kernel
def t161541 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161541_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,0,10,3,5] [12] [] t161541 = true := by
  decide +kernel
def t161540 : CertTree := (.branch false t188481 [(2,t188482),(4,t188483)])
theorem t161540_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,10,12,3,5] [] [] t161540 = true := by
  dsimp only [t161540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188481_ok,t188482_ok,t188483_ok]
  decide +kernel
def t161539 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161539_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,9,10,0,3,5] [] [] t161539 = true := by
  decide +kernel
def t161538 : CertTree := (.conflictDup 0 3 6 8)
theorem t161538_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,9,10,0,3,5] [] [] t161538 = true := by
  decide +kernel
def t161537 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161537_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,10,0,3,5] [12] [] t161537 = true := by
  decide +kernel
def t123361 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t123361_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,11,10,9,3,5] [] [] t123361 = true := by
  decide +kernel
def t123360 : CertTree := (.conflictDup 3 6 8 11)
theorem t123360_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,0,10,9,3,5] [] [] t123360 = true := by
  decide +kernel
def t123359 : CertTree := (.conflictDup 1 3 8 11)
theorem t123359_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,0,10,9,3,5] [] [] t123359 = true := by
  decide +kernel
def t123358 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123358_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,0,10,9,3,5] [11] [] t123358 = true := by
  decide +kernel
def t123357 : CertTree := (.conflictDup 5 7 8 10)
theorem t123357_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,11,9,10,3,5] [] [] t123357 = true := by
  decide +kernel
def t123356 : CertTree := (.conflictDup 4 6 8 10)
theorem t123356_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,0,9,10,3,5] [] [] t123356 = true := by
  decide +kernel
def t123355 : CertTree := (.conflictDup 0 3 8 11)
theorem t123355_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,0,9,10,3,5] [] [] t123355 = true := by
  decide +kernel
def t123354 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123354_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,0,9,10,3,5] [11] [] t123354 = true := by
  decide +kernel
def t123353 : CertTree := (.conflictDup 6 8 8 11)
theorem t123353_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,9,11,3,5] [] [] t123353 = true := by
  decide +kernel
def t123352 : CertTree := (.dual 9998 [(769,p 0xb96940b49c524c3c618830c2),(1539,p 0x4a52)] [])
theorem t123352_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,10,9,0,3,5] [] [] t123352 = true := by
  decide +kernel
def t123351 : CertTree := (.conflictDup 1 4 5 8)
theorem t123351_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,10,9,0,3,5] [] [] t123351 = true := by
  decide +kernel
def t123350 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123350_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,9,0,3,5] [11] [] t123350 = true := by
  decide +kernel
def t123349 : CertTree := (.conflictDup 3 5 8 10)
theorem t123349_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,0,9,11,3,5] [] [] t123349 = true := by
  decide +kernel
def t123348 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123348_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,11,9,0,3,5] [] [] t123348 = true := by
  decide +kernel
def t123347 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123347_ok : checkTreeNode 12 85 12 [1,6,11,4,10,2,0,9,0,3,5] [] [] t123347 = true := by
  decide +kernel
def t123346 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123346_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,0,9,0,3,5] [11] [] t123346 = true := by
  decide +kernel
def t123345 : CertTree := (.branch false t161541 [(2,t161542),(4,t161543),(7,t161544)])
theorem t123345_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,9,0,10,3,5] [] [] t123345 = true := by
  dsimp only [t123345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161541_ok,t161542_ok,t161543_ok,t161544_ok]
  decide +kernel
def t123344 : CertTree := (.branch false t161537 [(2,t161538),(4,t161539),(8,t161540)])
theorem t123344_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,9,10,0,3,5] [] [] t123344 = true := by
  dsimp only [t123344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161537_ok,t161538_ok,t161539_ok,t161540_ok]
  decide +kernel
def t86373 : CertTree := (.branch false t123358 [(2,t123359),(4,t123360),(6,t123361)])
theorem t86373_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,10,9,3,5] [] [] t86373 = true := by
  dsimp only [t86373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123358_ok,t123359_ok,t123360_ok,t123361_ok]
  decide +kernel
def t86372 : CertTree := (.conflictDup 5 7 8 10)
theorem t86372_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,0,9,3,5] [] [] t86372 = true := by
  decide +kernel
def t86371 : CertTree := (.conflictDup 4 6 8 10)
theorem t86371_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,0,9,3,5] [] [] t86371 = true := by
  decide +kernel
def t86370 : CertTree := (.conflictDup 0 3 8 11)
theorem t86370_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,0,9,3,5] [] [] t86370 = true := by
  decide +kernel
def t86369 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86369_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,0,9,3,5] [10] [] t86369 = true := by
  decide +kernel
def t86368 : CertTree := (.branch false t123354 [(2,t123355),(4,t123356),(6,t123357)])
theorem t86368_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,9,10,3,5] [] [] t86368 = true := by
  dsimp only [t86368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123354_ok,t123355_ok,t123356_ok,t123357_ok]
  decide +kernel
def t86367 : CertTree := (.branch false t123350 [(2,t123351),(4,t123352),(8,t123353)])
theorem t86367_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,9,0,3,5] [] [] t86367 = true := by
  dsimp only [t86367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123350_ok,t123351_ok,t123352_ok,t123353_ok]
  decide +kernel
def t86366 : CertTree := (.branch false t123346 [(2,t123347),(6,t123348),(8,t123349)])
theorem t86366_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,9,0,3,5] [] [] t86366 = true := by
  dsimp only [t86366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123346_ok,t123347_ok,t123348_ok,t123349_ok]
  decide +kernel
def t86365 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t86365_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,9,0,3,5] [] [] t86365 = true := by
  decide +kernel
def t86364 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86364_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,9,0,3,5] [10] [] t86364 = true := by
  decide +kernel
def t86363 : CertTree := (.advance 5 7 t123345)
theorem t86363_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,0,10,3,5] [] [] t86363 = true := by
  dsimp only [t86363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123345_ok]
  decide +kernel
def t86362 : CertTree := (.advance 5 7 t123344)
theorem t86362_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,10,0,3,5] [] [] t86362 = true := by
  dsimp only [t86362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123344_ok]
  decide +kernel
def t86361 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t86361_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,9,0,0,3,5] [] [] t86361 = true := by
  decide +kernel
def t86360 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86360_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,9,0,0,3,5] [] [] t86360 = true := by
  decide +kernel
def t86359 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86359_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,0,0,3,5] [10] [] t86359 = true := by
  decide +kernel
def t50513 : CertTree := (.branch false t86369 [(2,t86370),(4,t86371),(6,t86372),(7,t86373)])
theorem t50513_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,0,9,3,5] [] [] t50513 = true := by
  dsimp only [t50513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86369_ok,t86370_ok,t86371_ok,t86372_ok,t86373_ok]
  decide +kernel
def t50512 : CertTree := (.branch false t86364 [(2,t86365),(4,t86366),(6,t86367),(8,t86368)])
theorem t50512_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,9,0,3,5] [] [] t50512 = true := by
  dsimp only [t50512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86364_ok,t86365_ok,t86366_ok,t86367_ok,t86368_ok]
  decide +kernel
def t50511 : CertTree := (.branch false t86359 [(2,t86360),(4,t86361),(7,t86362),(8,t86363)])
theorem t50511_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,0,0,3,5] [] [] t50511 = true := by
  dsimp only [t50511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86359_ok,t86360_ok,t86361_ok,t86362_ok,t86363_ok]
  decide +kernel
def t50510 : CertTree := (.dual 10004 [(417,p 0xbaeb94730839441c834618830c2),(625,p 0xbae890730739439c834418820c2),(833,p 0xaa239ce)] [])
theorem t50510_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,0,0,3,5] [] [] t50510 = true := by
  decide +kernel
def t50509 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t50509_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,0,0,3,5] [] [] t50509 = true := by
  decide +kernel
def t50508 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50508_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,0,0,3,5] [9] [] t50508 = true := by
  decide +kernel
def t26350 : CertTree := (.branch false t50508 [(2,t50509),(4,t50510),(6,t50511),(7,t50512),(8,t50513)])
theorem t26350_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,0,0,3,5] [] [] t26350 = true := by
  dsimp only [t26350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50508_ok,t50509_ok,t50510_ok,t50511_ok,t50512_ok,t50513_ok]
  decide +kernel
def t13065 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13065_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,7,3,5] [] [] t13065 = true := by
  decide +kernel
def t13064 : CertTree := (.dual 10000 [(625,p 0x172d2816938b4988a27922082),(833,p 0xb4a469638e1882),(625,p 0x59238a1082),(209,p 0x1238a1082),(625,p 0x10840a1082)] [])
theorem t13064_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,7,0,3,5] [] [] t13064 = true := by
  decide +kernel
def t13063 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t13063_ok : checkTreeNode 12 85 8 [1,0,0,0,7,2,4,0,0,3,5] [] [] t13063 = true := by
  decide +kernel
def t13062 : CertTree := (.dual 80 [(4,p 0x175cb41c5a0c44829079a3082),(2,p 0x175cb41c520c4472907922082),(5,p 0xa4a438a1082),(5,p 0x38a1082),(4,p 0xa1082)] [])
theorem t13062_ok : checkTreeNode 12 85 8 [1,0,0,7,0,2,4,0,0,3,5] [] [] t13062 = true := by
  decide +kernel
def t13061 : CertTree := (.dual 10006 [(313,p 0x175cb41c5a0c4d11c831e3882),(223,p 0x175cb41c5a0c44f1c83122082),(535,p 0x1744841c420c3c910830e1882),(268,p 0x1744841c420c34910830e1882),(849,p 0x4a5210840a1082)] [])
theorem t13061_ok : checkTreeNode 12 85 8 [1,0,7,0,0,2,4,0,0,3,5] [] [] t13061 = true := by
  decide +kernel
def t13060 : CertTree := (.conflictDup 0 2 9 11)
theorem t13060_ok : checkTreeNode 12 85 8 [1,7,0,0,0,2,4,0,0,3,5] [] [] t13060 = true := by
  decide +kernel
def t13059 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t13059_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,0,3,5] [7] [] t13059 = true := by
  decide +kernel
def t13058 : CertTree := (.dual 9998 [(205,p 0xbae59cc2ce52279a3082),(137,p 0xba239cc1ce51a58e1882),(206,p 0xba239cc1ce51a48e1882),(753,p 0xb9e39cc1ce51a48e1882),(137,p 0x99e39cc1ce51a48e1882),(343,p 0x99e39cc1ce51a38e1882),(411,p 0x99e39cc1ce51638e1882)] [])
theorem t13058_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,7,3,5] [] [] t13058 = true := by
  decide +kernel
def t13057 : CertTree := (.dual 10000 [(526,p 0x172d282e51cc28e52269a3082),(527,p 0x172d282239cc1ce51a58e1882),(1052,p 0x38a1082),(263,p 0xa1082)] [])
theorem t13057_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,7,0,3,5] [] [] t13057 = true := by
  decide +kernel
def t13056 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t13056_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,7,0,0,3,5] [] [] t13056 = true := by
  decide +kernel
def t13055 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t13055_ok : checkTreeNode 12 85 8 [1,0,0,7,4,2,0,0,0,3,5] [] [] t13055 = true := by
  decide +kernel
def t13054 : CertTree := (.dual 10000 [(91,p 0x175d528e612728f1c831a3082),(1545,p 0x1755120e60e728d14830e1882),(182,p 0x174cf1ce60e728d10830e1882),(273,p 0x2a89e39cc10840e1882),(545,p 0x21080a1082)] [])
theorem t13054_ok : checkTreeNode 12 85 8 [1,0,7,0,4,2,0,0,0,3,5] [] [] t13054 = true := by
  decide +kernel
def t13053 : CertTree := (.conflictDup 0 2 9 11)
theorem t13053_ok : checkTreeNode 12 85 8 [1,7,0,0,4,2,0,0,0,3,5] [] [] t13053 = true := by
  decide +kernel
def t13052 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t13052_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,0,3,5] [7] [] t13052 = true := by
  decide +kernel
def t13051 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t13051_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,7,6,3,5] [] [] t13051 = true := by
  decide +kernel
def t13050 : CertTree := (.conflictDup 5 7 8 10)
theorem t13050_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,7,0,6,3,5] [] [] t13050 = true := by
  decide +kernel
def t13049 : CertTree := (.conflictDup 4 6 8 10)
theorem t13049_ok : checkTreeNode 12 85 8 [1,0,0,4,7,2,0,0,6,3,5] [] [] t13049 = true := by
  decide +kernel
def t13048 : CertTree := (.dual 9998 [(563,p 0x5d320e61e394818a3122082),(845,p 0x5d320e61e314814a3122082),(141,p 0x2278e730d14a4122082),(352,p 0xf1ce60a1082)] [])
theorem t13048_ok : checkTreeNode 12 85 8 [1,0,7,4,0,2,0,0,6,3,5] [] [] t13048 = true := by
  decide +kernel
def t13047 : CertTree := (.conflictDup 0 2 9 11)
theorem t13047_ok : checkTreeNode 12 85 8 [1,7,0,4,0,2,0,0,6,3,5] [] [] t13047 = true := by
  decide +kernel
def t13046 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13046_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,0,6,3,5] [7] [] t13046 = true := by
  decide +kernel
def t13045 : CertTree := (.advance 9 11 t26350)
theorem t13045_ok : checkTreeNode 12 85 8 [1,6,0,4,0,2,0,0,0,3,5] [] [] t13045 = true := by
  dsimp only [t13045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26350_ok]
  decide +kernel
def t5738 : CertTree := (.branch false t13059 [(1,t13060),(2,t13061),(3,t13062),(4,t13063),(7,t13064),(8,t13065)])
theorem t5738_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,4,0,0,3,5] [] [] t5738 = true := by
  dsimp only [t5738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13059_ok,t13060_ok,t13061_ok,t13062_ok,t13063_ok,t13064_ok,t13065_ok]
  decide +kernel
def t5737 : CertTree := (.branch false t13052 [(1,t13053),(2,t13054),(3,t13055),(6,t13056),(7,t13057),(8,t13058)])
theorem t5737_ok : checkTreeNode 12 85 7 [1,0,0,0,4,2,0,0,0,3,5] [] [] t5737 = true := by
  dsimp only [t5737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13052_ok,t13053_ok,t13054_ok,t13055_ok,t13056_ok,t13057_ok,t13058_ok]
  decide +kernel
def t5736 : CertTree := (.branch false t13046 [(1,t13047),(2,t13048),(4,t13049),(6,t13050),(7,t13051)])
theorem t5736_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,6,3,5] [] [] t5736 = true := by
  dsimp only [t5736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13046_ok,t13047_ok,t13048_ok,t13049_ok,t13050_ok,t13051_ok]
  decide +kernel
def t5735 : CertTree := (.dual 10005 [(182,p 0x172d282e59cc4c829079a3082),(182,p 0x172d282e59cc44829069a3082),(909,p 0x172d282241cc3c62904922082),(454,p 0xa1082)] [])
theorem t5735_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,6,0,3,5] [] [] t5735 = true := by
  decide +kernel
def t5734 : CertTree := (.conflictDup 5 7 9 11)
theorem t5734_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,6,0,0,3,5] [] [] t5734 = true := by
  decide +kernel
def t5733 : CertTree := (.conflictDup 4 6 9 11)
theorem t5733_ok : checkTreeNode 12 85 7 [1,0,0,4,6,2,0,0,0,3,5] [] [] t5733 = true := by
  decide +kernel
def t5732 : CertTree := (.dual 10002 [(278,p 0x175d320e61e394818a3122082),(833,p 0x175d320e61e314814a3122082),(556,p 0x174d120e61a314814a3122082),(833,p 0x39ce)] [])
theorem t5732_ok : checkTreeNode 12 85 7 [1,0,6,4,0,2,0,0,0,3,5] [] [] t5732 = true := by
  decide +kernel
def t5731 : CertTree := (.advance 0 2 t13045)
theorem t5731_ok : checkTreeNode 12 85 7 [1,6,0,4,0,2,0,0,0,3,5] [] [] t5731 = true := by
  dsimp only [t5731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13045_ok]
  decide +kernel
def t5730 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5730_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,0,3,5] [6] [] t5730 = true := by
  decide +kernel
def t2111 : CertTree := (.advance 5 7 t5738)
theorem t2111_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,0,3,5] [] [] t2111 = true := by
  dsimp only [t2111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5738_ok]
  decide +kernel
def t2110 : CertTree := (.dual 10005 [(333,p 0xb96b50b5a4b96838b41889e7962882),(223,p 0xb96b50b5a4b96838a41889e6922082),(1000,p 0xb96b50b5a4890838841879648e1882),(555,p 0x172d6a1238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2110_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,5,3,0] [] [] t2110 = true := by
  decide +kernel
def t2109 : CertTree := (.dual 8 [(1,p 0xb96b5172d2812938949889a6922082),(2,p 0xb5ac1084)] [])
theorem t2109_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,5,0,3,0] [] [] t2109 = true := by
  decide +kernel
def t2108 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c21051e6962882),(1,p 0x5cb5a8bae4a0e21061a5922082),(2,p 0x5cb5a8bae420e21061a4922082),(3,p 0x2e5ad45d121071638e1882),(1,p 0x5cb5a8421010840a1082),(15,p 0x5ad6)] [])
theorem t2108_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,4,0,0,3,0] [] [] t2108 = true := by
  decide +kernel
def t2107 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c4472907962882),(223,p 0xb96b5175cb41c520c4472906922082),(1000,p 0xb96b51744841c420c3c529048e1882),(555,p 0xb96b5094a438a1082),(445,p 0x172d6a0a1082)] [])
theorem t2107_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,4,0,0,3,0] [] [] t2107 = true := by
  decide +kernel
def t2106 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c44f1c83162882),(223,p 0xb96b5175cb41c520c44f1883122082),(1000,p 0xb96b51744841c420c3cb10830e1882),(555,p 0x5cb5a84a5210840a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2106_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,4,0,0,3,0] [] [] t2106 = true := by
  decide +kernel
def t2105 : CertTree := (.conflictDup 0 2 5 7)
theorem t2105_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,4,0,0,3,0] [] [] t2105 = true := by
  decide +kernel
def t2104 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96838941889e6962882),(1,p 0x172d6a2eb92838841879a5922082),(2,p 0x172d6a2eb90838841879a4922082),(3,p 0xb96b51744841c69638e1882),(1,p 0x172d6a10840b10840a1082),(15,p 0x5ad6)] [])
theorem t2104_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,0,3,0] [5] [] t2104 = true := by
  decide +kernel
def t2103 : CertTree := (.advance 4 6 t5737)
theorem t2103_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,0,3,5] [] [] t2103 = true := by
  dsimp only [t2103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5737_ok]
  decide +kernel
def t2102 : CertTree := (.dual 10006 [(167,p 0xb96b50b5a4bae59cc2ce51e69a3082),(389,p 0xb96b50b5a4baa49cc24e51e69a3082),(833,p 0xb96b50b5a4a9e39cc1ce51a38e1882),(278,p 0x5cb5a85ad24cf1ce61238e1882)] [])
theorem t2102_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,5,3,0] [] [] t2102 = true := by
  decide +kernel
def t2101 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc20e51a6922082),(2,p 0xb5ac1084)] [])
theorem t2101_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,5,0,3,0] [] [] t2101 = true := by
  decide +kernel
def t2100 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c21051e6962882),(1,p 0x5cb5a8bae4a0e21061a5922082),(2,p 0x5cb5a8bae420e21061a4922082),(3,p 0x2e5ad45d121071638e1882),(1,p 0x5cb5a8421010840a1082),(15,p 0x5ad6)] [])
theorem t2100_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,5,0,0,3,0] [] [] t2100 = true := by
  decide +kernel
def t2099 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2099_ok : checkTreeNode 12 85 6 [1,0,0,5,4,2,0,0,0,3,0] [] [] t2099 = true := by
  decide +kernel
def t2098 : CertTree := (.dual 10004 [(738,p 0xb96b5175d528e612728f18831a3082),(205,p 0xb96b51754f1ce60e728910830e1882),(41,p 0x172d6a2ea9e39cc1ce50e1882),(205,p 0xb96b51544f1ce60e1882),(204,p 0xb96b51321080e1882),(41,p 0xb5ac4a52)] [])
theorem t2098_ok : checkTreeNode 12 85 6 [1,0,5,0,4,2,0,0,0,3,0] [] [] t2098 = true := by
  decide +kernel
def t2097 : CertTree := (.conflictDup 0 2 4 6)
theorem t2097_ok : checkTreeNode 12 85 6 [1,5,0,0,4,2,0,0,0,3,0] [] [] t2097 = true := by
  decide +kernel
def t2096 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc20e51e6962882),(1,p 0x172d6a2eba641cc1ce51a5922082),(2,p 0x172d6a2eba241cc1ce51a4922082),(3,p 0xb96b5174511ce61638e1882),(1,p 0x172d6a2239ce10840a1082),(15,p 0x5ad6)] [])
theorem t2096_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,0,3,0] [5] [] t2096 = true := by
  decide +kernel
def t2095 : CertTree := (.branch false t5730 [(1,t5731),(2,t5732),(4,t5733),(6,t5734),(7,t5735),(8,t5736)])
theorem t2095_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,0,3,5] [] [] t2095 = true := by
  dsimp only [t2095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5730_ok,t5731_ok,t5732_ok,t5733_ok,t5734_ok,t5735_ok,t5736_ok]
  decide +kernel
def t2094 : CertTree := (.dual 10001 [(1111,p 0xb96b50b5a4ba649cc3c72905922082),(556,p 0xb96b50b5a499e39cc34629048e1882),(555,p 0x2d6b0a1082)] [])
theorem t2094_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,5,3,0] [] [] t2094 = true := by
  decide +kernel
def t2093 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2093_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,5,0,3,0] [] [] t2093 = true := by
  decide +kernel
def t2092 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c420c3c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t2092_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,5,0,0,3,0] [] [] t2092 = true := by
  decide +kernel
def t2091 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2091_ok : checkTreeNode 12 85 6 [1,0,0,4,5,2,0,0,0,3,0] [] [] t2091 = true := by
  decide +kernel
def t2090 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2090_ok : checkTreeNode 12 85 6 [1,0,5,4,0,2,0,0,0,3,0] [] [] t2090 = true := by
  decide +kernel
def t2089 : CertTree := (.dual 10003 [(233,p 0xb96b5175d72ce62641483c618830c2),(465,p 0xb96b5175d120e61e394824418820c2),(232,p 0xb96b5175d120e61e314824418820c2),(465,p 0xb96b51755120e61e314824418820c2),(465,p 0xb5ac4a52),(3954,p 0x5ad6)] [])
theorem t2089_ok : checkTreeNode 12 85 6 [1,5,0,4,0,2,0,0,0,3,0] [] [] t2089 = true := by
  decide +kernel
def t2088 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t2088_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,0,3,0] [5] [] t2088 = true := by
  decide +kernel
def t605 : CertTree := (.branch false t2104 [(1,t2105),(2,t2106),(3,t2107),(4,t2108),(7,t2109),(8,t2110),(10,t2111)])
theorem t605_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,4,0,0,3,0] [] [] t605 = true := by
  dsimp only [t605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2104_ok,t2105_ok,t2106_ok,t2107_ok,t2108_ok,t2109_ok,t2110_ok,t2111_ok]
  decide +kernel
def t604 : CertTree := (.branch false t2096 [(1,t2097),(2,t2098),(3,t2099),(6,t2100),(7,t2101),(8,t2102),(10,t2103)])
theorem t604_ok : checkTreeNode 12 85 5 [1,0,0,0,4,2,0,0,0,3,0] [] [] t604 = true := by
  dsimp only [t604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2096_ok,t2097_ok,t2098_ok,t2099_ok,t2100_ok,t2101_ok,t2102_ok,t2103_ok]
  decide +kernel
def t603 : CertTree := (.branch false t2088 [(1,t2089),(2,t2090),(4,t2091),(6,t2092),(7,t2093),(8,t2094),(10,t2095)])
theorem t603_ok : checkTreeNode 12 85 5 [1,0,0,4,0,2,0,0,0,3,0] [] [] t603 = true := by
  dsimp only [t603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2088_ok,t2089_ok,t2090_ok,t2091_ok,t2092_ok,t2093_ok,t2094_ok,t2095_ok]
  decide +kernel
end Pure12L85
