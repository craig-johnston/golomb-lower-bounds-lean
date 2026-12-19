import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209350 : CertTree := (.conflictDup 3 6 7 10)
theorem t209350_ok : checkTreeNode 12 85 16 [1,6,0,5,3,15,11,9,4,10,2] [] [] t209350 = true := by
  decide +kernel
def t209349 : CertTree := (.conflictDup 2 5 7 10)
theorem t209349_ok : checkTreeNode 12 85 16 [1,6,15,5,3,0,11,9,4,10,2] [] [] t209349 = true := by
  decide +kernel
def t209348 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209348_ok : checkTreeNode 12 85 16 [1,6,0,5,3,0,11,9,4,10,2] [15] [] t209348 = true := by
  decide +kernel
def t205330 : CertTree := (.conflictDup 4 7 7 11)
theorem t205330_ok : checkTreeNode 12 85 15 [1,6,0,5,3,14,10,12,4,9,2] [] [] t205330 = true := by
  decide +kernel
def t205329 : CertTree := (.conflictDup 1 4 7 10)
theorem t205329_ok : checkTreeNode 12 85 15 [1,6,14,5,3,0,10,12,4,9,2] [] [] t205329 = true := by
  decide +kernel
def t205328 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205328_ok : checkTreeNode 12 85 15 [1,6,0,5,3,0,10,12,4,9,2] [14] [] t205328 = true := by
  decide +kernel
def t205327 : CertTree := (.branch false t209348 [(2,t209349),(5,t209350)])
theorem t205327_ok : checkTreeNode 12 85 15 [1,6,0,5,3,0,11,9,4,10,2] [] [] t205327 = true := by
  dsimp only [t205327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209348_ok,t209349_ok,t209350_ok]
  decide +kernel
def t194757 : CertTree := (.branch false t205328 [(2,t205329),(5,t205330)])
theorem t194757_ok : checkTreeNode 12 85 14 [1,6,0,5,3,0,10,12,4,9,2] [] [] t194757 = true := by
  dsimp only [t194757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205328_ok,t205329_ok,t205330_ok]
  decide +kernel
def t194756 : CertTree := (.advance 8 10 t205327)
theorem t194756_ok : checkTreeNode 12 85 14 [1,6,0,5,3,0,11,9,4,10,2] [] [] t194756 = true := by
  dsimp only [t194756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205327_ok]
  decide +kernel
def t194755 : CertTree := (.conflictDup 4 6 8 11)
theorem t194755_ok : checkTreeNode 12 85 14 [1,6,0,5,3,13,9,11,4,10,2] [] [] t194755 = true := by
  decide +kernel
def t194754 : CertTree := (.conflictDup 1 5 7 11)
theorem t194754_ok : checkTreeNode 12 85 14 [1,6,13,5,3,0,9,11,4,10,2] [] [] t194754 = true := by
  decide +kernel
def t194753 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194753_ok : checkTreeNode 12 85 14 [1,6,0,5,3,0,9,11,4,10,2] [13] [] t194753 = true := by
  decide +kernel
def t173378 : CertTree := (.advance 8 10 t194757)
theorem t173378_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,10,12,4,9,2] [] [] t173378 = true := by
  dsimp only [t173378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194757_ok]
  decide +kernel
def t173377 : CertTree := (.conflictDup 4 6 8 11)
theorem t173377_ok : checkTreeNode 12 85 13 [1,6,0,5,3,12,10,0,4,9,2] [] [] t173377 = true := by
  decide +kernel
def t173376 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t173376_ok : checkTreeNode 12 85 13 [1,6,12,5,3,0,10,0,4,9,2] [] [] t173376 = true := by
  decide +kernel
def t173375 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173375_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,10,0,4,9,2] [12] [] t173375 = true := by
  decide +kernel
def t173374 : CertTree := (.advance 7 9 t194756)
theorem t173374_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,11,9,4,10,2] [] [] t173374 = true := by
  dsimp only [t173374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194756_ok]
  decide +kernel
def t173373 : CertTree := (.branch false t194753 [(2,t194754),(5,t194755)])
theorem t173373_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,9,11,4,10,2] [] [] t173373 = true := by
  dsimp only [t173373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194753_ok,t194754_ok,t194755_ok]
  decide +kernel
def t139193 : CertTree := (.conflictDup 5 7 8 11)
theorem t139193_ok : checkTreeNode 12 85 12 [1,6,0,0,3,5,11,9,4,10,2] [] [] t139193 = true := by
  decide +kernel
def t139192 : CertTree := (.conflictDup 3 5 8 10)
theorem t139192_ok : checkTreeNode 12 85 12 [1,6,0,11,3,5,0,9,4,10,2] [] [] t139192 = true := by
  decide +kernel
def t139191 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t139191_ok : checkTreeNode 12 85 12 [1,6,11,0,3,5,0,9,4,10,2] [] [] t139191 = true := by
  decide +kernel
def t139190 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139190_ok : checkTreeNode 12 85 12 [1,6,0,0,3,5,0,9,4,10,2] [11] [] t139190 = true := by
  decide +kernel
def t139189 : CertTree := (.conflictDup 7 9 9 11)
theorem t139189_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,0,9,4,11,2] [] [] t139189 = true := by
  decide +kernel
def t139188 : CertTree := (.conflictDup 1 3 5 7)
theorem t139188_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,11,9,4,0,2] [] [] t139188 = true := by
  decide +kernel
def t139187 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t139187_ok : checkTreeNode 12 85 12 [1,6,10,11,3,5,0,9,4,0,2] [] [] t139187 = true := by
  decide +kernel
def t139186 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139186_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,0,9,4,0,2] [11] [] t139186 = true := by
  decide +kernel
def t139185 : CertTree := (.conflictDup 1 3 8 10)
theorem t139185_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,10,4,11,2] [] [] t139185 = true := by
  decide +kernel
def t139184 : CertTree := (.conflictDup 0 3 5 7)
theorem t139184_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,11,10,4,0,2] [] [] t139184 = true := by
  decide +kernel
def t139183 : CertTree := (.conflictDup 3 5 7 9)
theorem t139183_ok : checkTreeNode 12 85 12 [1,6,9,11,3,5,0,10,4,0,2] [] [] t139183 = true := by
  decide +kernel
def t139182 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139182_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,10,4,0,2] [11] [] t139182 = true := by
  decide +kernel
def t139181 : CertTree := (.branch false t173375 [(2,t173376),(5,t173377),(7,t173378)])
theorem t139181_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,10,0,4,9,2] [] [] t139181 = true := by
  dsimp only [t139181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173375_ok,t173376_ok,t173377_ok,t173378_ok]
  decide +kernel
def t139180 : CertTree := (.advance 9 11 t173374)
theorem t139180_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,11,9,4,10,2] [] [] t139180 = true := by
  dsimp only [t139180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173374_ok]
  decide +kernel
def t139179 : CertTree := (.conflictDup 4 6 8 10)
theorem t139179_ok : checkTreeNode 12 85 12 [1,6,0,5,3,11,0,9,4,10,2] [] [] t139179 = true := by
  decide +kernel
def t139178 : CertTree := (.conflictDup 2 4 8 11)
theorem t139178_ok : checkTreeNode 12 85 12 [1,6,11,5,3,0,0,9,4,10,2] [] [] t139178 = true := by
  decide +kernel
def t139177 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139177_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,0,9,4,10,2] [11] [] t139177 = true := by
  decide +kernel
def t139176 : CertTree := (.advance 9 11 t173373)
theorem t139176_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,9,11,4,10,2] [] [] t139176 = true := by
  dsimp only [t139176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173373_ok]
  decide +kernel
def t139175 : CertTree := (.conflictDup 4 6 8 10)
theorem t139175_ok : checkTreeNode 12 85 12 [1,6,0,5,3,11,9,0,4,10,2] [] [] t139175 = true := by
  decide +kernel
def t139174 : CertTree := (.conflictDup 2 4 8 11)
theorem t139174_ok : checkTreeNode 12 85 12 [1,6,11,5,3,0,9,0,4,10,2] [] [] t139174 = true := by
  decide +kernel
def t139173 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139173_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,9,0,4,10,2] [11] [] t139173 = true := by
  decide +kernel
def t139172 : CertTree := (.conflictDup 4 6 9 11)
theorem t139172_ok : checkTreeNode 12 85 12 [1,6,0,5,3,10,9,0,4,11,2] [] [] t139172 = true := by
  decide +kernel
def t139171 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t139171_ok : checkTreeNode 12 85 12 [1,6,0,5,3,10,9,11,4,0,2] [] [] t139171 = true := by
  decide +kernel
def t139170 : CertTree := (.conflictDup 2 5 5 7)
theorem t139170_ok : checkTreeNode 12 85 12 [1,6,11,5,3,10,9,0,4,0,2] [] [] t139170 = true := by
  decide +kernel
def t139169 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139169_ok : checkTreeNode 12 85 12 [1,6,0,5,3,10,9,0,4,0,2] [11] [] t139169 = true := by
  decide +kernel
def t139168 : CertTree := (.conflictDup 3 6 8 11)
theorem t139168_ok : checkTreeNode 12 85 12 [1,6,0,5,3,9,10,0,4,11,2] [] [] t139168 = true := by
  decide +kernel
def t139167 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t139167_ok : checkTreeNode 12 85 12 [1,6,0,5,3,9,10,11,4,0,2] [] [] t139167 = true := by
  decide +kernel
def t139166 : CertTree := (.conflictDup 2 5 5 7)
theorem t139166_ok : checkTreeNode 12 85 12 [1,6,11,5,3,9,10,0,4,0,2] [] [] t139166 = true := by
  decide +kernel
def t139165 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139165_ok : checkTreeNode 12 85 12 [1,6,0,5,3,9,10,0,4,0,2] [11] [] t139165 = true := by
  decide +kernel
def t139164 : CertTree := (.conflictDup 0 3 9 11)
theorem t139164_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,0,10,4,11,2] [] [] t139164 = true := by
  decide +kernel
def t139163 : CertTree := (.dual 10 [(1,p 0xb96a48b52068c41852082902),(2,p 0x5a94)] [])
theorem t139163_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,11,10,4,0,2] [] [] t139163 = true := by
  decide +kernel
def t139162 : CertTree := (.conflictDup 3 5 7 9)
theorem t139162_ok : checkTreeNode 12 85 12 [1,7,5,11,3,6,0,10,4,0,2] [] [] t139162 = true := by
  decide +kernel
def t139161 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139161_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,0,10,4,0,2] [11] [] t139161 = true := by
  decide +kernel
def t139160 : CertTree := (.conflictDup 0 3 9 11)
theorem t139160_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,10,0,4,11,2] [] [] t139160 = true := by
  decide +kernel
def t139159 : CertTree := (.dual 5000 [(357,p 0x172d4916a40b51c78c41852082902),(536,p 0x5cb5242908)] [])
theorem t139159_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,10,11,4,0,2] [] [] t139159 = true := by
  decide +kernel
def t139158 : CertTree := (.conflictDup 2 4 5 7)
theorem t139158_ok : checkTreeNode 12 85 12 [1,7,5,11,3,6,10,0,4,0,2] [] [] t139158 = true := by
  decide +kernel
def t139157 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t139157_ok : checkTreeNode 12 85 12 [1,7,5,0,3,6,10,0,4,0,2] [11] [] t139157 = true := by
  decide +kernel
def t100498 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t100498_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,10,4,9,2] [] [] t100498 = true := by
  decide +kernel
def t100497 : CertTree := (.conflictDup 5 7 8 11)
theorem t100497_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,10,0,4,9,2] [] [] t100497 = true := by
  decide +kernel
def t100496 : CertTree := (.conflictDup 3 5 8 10)
theorem t100496_ok : checkTreeNode 12 85 11 [1,6,0,10,3,5,0,0,4,9,2] [] [] t100496 = true := by
  decide +kernel
def t100495 : CertTree := (.dual 8 [(1,p 0x99e39cc1ce51a2106),(1,p 0x2678e73073942908),(1,p 0x133c73982908)] [])
theorem t100495_ok : checkTreeNode 12 85 11 [1,6,10,0,3,5,0,0,4,9,2] [] [] t100495 = true := by
  decide +kernel
def t100494 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t100494_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,0,4,9,2] [10] [] t100494 = true := by
  decide +kernel
def t100493 : CertTree := (.branch false t139190 [(2,t139191),(3,t139192),(6,t139193)])
theorem t100493_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,9,4,10,2] [] [] t100493 = true := by
  dsimp only [t100493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139190_ok,t139191_ok,t139192_ok,t139193_ok]
  decide +kernel
def t100492 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100492_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,10,9,4,0,2] [] [] t100492 = true := by
  decide +kernel
def t100491 : CertTree := (.conflictDup 3 5 7 9)
theorem t100491_ok : checkTreeNode 12 85 11 [1,6,0,10,3,5,0,9,4,0,2] [] [] t100491 = true := by
  decide +kernel
def t100490 : CertTree := (.branch false t139186 [(3,t139187),(6,t139188),(9,t139189)])
theorem t100490_ok : checkTreeNode 12 85 11 [1,6,10,0,3,5,0,9,4,0,2] [] [] t100490 = true := by
  dsimp only [t100490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139186_ok,t139187_ok,t139188_ok,t139189_ok]
  decide +kernel
def t100489 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100489_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,9,4,0,2] [10] [] t100489 = true := by
  decide +kernel
def t100488 : CertTree := (.conflictDup 5 7 8 10)
theorem t100488_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,9,0,4,10,2] [] [] t100488 = true := by
  decide +kernel
def t100487 : CertTree := (.conflictDup 5 7 7 9)
theorem t100487_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,9,10,4,0,2] [] [] t100487 = true := by
  decide +kernel
def t100486 : CertTree := (.dual 3334 [(31,p 0xb96a4972d0716830b4144a083c718838c2),(185,p 0x5cb524b9283894184a0a3c618830c2),(463,p 0xb96a48942018c6)] [])
theorem t100486_ok : checkTreeNode 12 85 11 [1,6,0,10,3,5,9,0,4,0,2] [] [] t100486 = true := by
  decide +kernel
def t100485 : CertTree := (.conflictDup 0 3 4 7)
theorem t100485_ok : checkTreeNode 12 85 11 [1,6,10,0,3,5,9,0,4,0,2] [] [] t100485 = true := by
  decide +kernel
def t100484 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t100484_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,9,0,4,0,2] [10] [] t100484 = true := by
  decide +kernel
def t100483 : CertTree := (.conflictDup 0 3 8 11)
theorem t100483_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,0,4,10,2] [] [] t100483 = true := by
  decide +kernel
def t100482 : CertTree := (.branch false t139182 [(3,t139183),(6,t139184),(9,t139185)])
theorem t100482_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,10,4,0,2] [] [] t100482 = true := by
  dsimp only [t100482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139182_ok,t139183_ok,t139184_ok,t139185_ok]
  decide +kernel
def t100481 : CertTree := (.conflictDup 1 3 5 7)
theorem t100481_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,10,0,4,0,2] [] [] t100481 = true := by
  decide +kernel
def t100480 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100480_ok : checkTreeNode 12 85 11 [1,6,9,10,3,5,0,0,4,0,2] [] [] t100480 = true := by
  decide +kernel
def t100479 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100479_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,0,4,0,2] [10] [] t100479 = true := by
  decide +kernel
def t100478 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t100478_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,6,10,4,7,2] [] [] t100478 = true := by
  decide +kernel
def t100477 : CertTree := (.conflictDup 4 6 8 11)
theorem t100477_ok : checkTreeNode 12 85 11 [1,0,0,5,3,10,6,0,4,7,2] [] [] t100477 = true := by
  decide +kernel
def t100476 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439881cc3162882)] [])
theorem t100476_ok : checkTreeNode 12 85 11 [1,0,10,5,3,0,6,0,4,7,2] [] [] t100476 = true := by
  decide +kernel
def t100475 : CertTree := (.conflictDup 0 2 8 10)
theorem t100475_ok : checkTreeNode 12 85 11 [1,10,0,5,3,0,6,0,4,7,2] [] [] t100475 = true := by
  decide +kernel
def t100474 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t100474_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,6,0,4,7,2] [10] [] t100474 = true := by
  decide +kernel
def t100473 : CertTree := (.dual 10000 [(1111,p 0x133c731431882c518828c2),(4445,p 0x1e318c)] [])
theorem t100473_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,10,4,9,2] [] [] t100473 = true := by
  decide +kernel
def t100472 : CertTree := (.advance 9 11 t139181)
theorem t100472_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,10,0,4,9,2] [] [] t100472 = true := by
  dsimp only [t100472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139181_ok]
  decide +kernel
def t100471 : CertTree := (.conflictDup 4 6 8 10)
theorem t100471_ok : checkTreeNode 12 85 11 [1,6,0,5,3,10,0,0,4,9,2] [] [] t100471 = true := by
  decide +kernel
def t100470 : CertTree := (.conflictDup 2 4 8 11)
theorem t100470_ok : checkTreeNode 12 85 11 [1,6,10,5,3,0,0,0,4,9,2] [] [] t100470 = true := by
  decide +kernel
def t100469 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t100469_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,0,4,9,2] [10] [] t100469 = true := by
  decide +kernel
def t100468 : CertTree := (.branch false t139177 [(2,t139178),(5,t139179),(6,t139180)])
theorem t100468_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,9,4,10,2] [] [] t100468 = true := by
  dsimp only [t100468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139177_ok,t139178_ok,t139179_ok,t139180_ok]
  decide +kernel
def t100467 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100467_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,10,9,4,0,2] [] [] t100467 = true := by
  decide +kernel
def t100466 : CertTree := (.conflictDup 4 6 7 9)
theorem t100466_ok : checkTreeNode 12 85 11 [1,6,0,5,3,10,0,9,4,0,2] [] [] t100466 = true := by
  decide +kernel
def t100465 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t100465_ok : checkTreeNode 12 85 11 [1,6,10,5,3,0,0,9,4,0,2] [] [] t100465 = true := by
  decide +kernel
def t100464 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t100464_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,9,4,0,2] [10] [] t100464 = true := by
  decide +kernel
def t100463 : CertTree := (.branch false t139173 [(2,t139174),(5,t139175),(7,t139176)])
theorem t100463_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,9,0,4,10,2] [] [] t100463 = true := by
  dsimp only [t100463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139173_ok,t139174_ok,t139175_ok,t139176_ok]
  decide +kernel
def t100462 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100462_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,9,10,4,0,2] [] [] t100462 = true := by
  decide +kernel
def t100461 : CertTree := (.branch false t139169 [(2,t139170),(7,t139171),(9,t139172)])
theorem t100461_ok : checkTreeNode 12 85 11 [1,6,0,5,3,10,9,0,4,0,2] [] [] t100461 = true := by
  dsimp only [t100461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139169_ok,t139170_ok,t139171_ok,t139172_ok]
  decide +kernel
def t100460 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t100460_ok : checkTreeNode 12 85 11 [1,6,10,5,3,0,9,0,4,0,2] [] [] t100460 = true := by
  decide +kernel
def t100459 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t100459_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,9,0,4,0,2] [10] [] t100459 = true := by
  decide +kernel
def t100458 : CertTree := (.conflictDup 4 6 9 11)
theorem t100458_ok : checkTreeNode 12 85 11 [1,6,0,5,3,9,0,0,4,10,2] [] [] t100458 = true := by
  decide +kernel
def t100457 : CertTree := (.dual 10001 [(405,p 0xb96a48b520b92730939441c834618830c2),(406,p 0xb96a48b520992730839439c834518828c2),(1081,p 0xb96a48739c18c6)] [])
theorem t100457_ok : checkTreeNode 12 85 11 [1,6,0,5,3,9,0,10,4,0,2] [] [] t100457 = true := by
  decide +kernel
def t100456 : CertTree := (.branch false t139165 [(2,t139166),(7,t139167),(9,t139168)])
theorem t100456_ok : checkTreeNode 12 85 11 [1,6,0,5,3,9,10,0,4,0,2] [] [] t100456 = true := by
  dsimp only [t100456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139165_ok,t139166_ok,t139167_ok,t139168_ok]
  decide +kernel
def t100455 : CertTree := (.conflictDup 0 3 3 6)
theorem t100455_ok : checkTreeNode 12 85 11 [1,6,10,5,3,9,0,0,4,0,2] [] [] t100455 = true := by
  decide +kernel
def t100454 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t100454_ok : checkTreeNode 12 85 11 [1,6,0,5,3,9,0,0,4,0,2] [10] [] t100454 = true := by
  decide +kernel
def t100453 : CertTree := (.conflictDup 1 3 9 11)
theorem t100453_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,0,4,10,2] [] [] t100453 = true := by
  decide +kernel
def t100452 : CertTree := (.branch false t139161 [(3,t139162),(6,t139163),(9,t139164)])
theorem t100452_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,10,4,0,2] [] [] t100452 = true := by
  dsimp only [t100452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139161_ok,t139162_ok,t139163_ok,t139164_ok]
  decide +kernel
def t100451 : CertTree := (.branch false t139157 [(3,t139158),(7,t139159),(9,t139160)])
theorem t100451_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,10,0,4,0,2] [] [] t100451 = true := by
  dsimp only [t100451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139157_ok,t139158_ok,t139159_ok,t139160_ok]
  decide +kernel
def t100450 : CertTree := (.conflictDup 0 3 3 5)
theorem t100450_ok : checkTreeNode 12 85 11 [1,7,5,10,3,6,0,0,4,0,2] [] [] t100450 = true := by
  decide +kernel
def t100449 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100449_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,0,4,0,2] [10] [] t100449 = true := by
  decide +kernel
def t62621 : CertTree := (.conflictDup 7 9 9 11)
theorem t62621_ok : checkTreeNode 12 85 10 [1,0,6,0,3,5,0,7,4,9,2] [] [] t62621 = true := by
  decide +kernel
def t62620 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t62620_ok : checkTreeNode 12 85 10 [1,0,6,0,3,5,9,7,4,0,2] [] [] t62620 = true := by
  decide +kernel
def t62619 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t62619_ok : checkTreeNode 12 85 10 [1,0,6,9,3,5,0,7,4,0,2] [] [] t62619 = true := by
  decide +kernel
def t62618 : CertTree := (.dual 10001 [(857,p 0xb96a48b520992730939468c41852082902),(286,p 0x2e5a922d482649cc20e51a2906),(3143,p 0x5294)] [])
theorem t62618_ok : checkTreeNode 12 85 10 [1,9,6,0,3,5,0,7,4,0,2] [] [] t62618 = true := by
  decide +kernel
def t62617 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62617_ok : checkTreeNode 12 85 10 [1,0,6,0,3,5,0,7,4,0,2] [9] [] t62617 = true := by
  decide +kernel
def t62616 : CertTree := (.branch false t100494 [(2,t100495),(3,t100496),(6,t100497),(7,t100498)])
theorem t62616_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,0,4,9,2] [] [] t62616 = true := by
  dsimp only [t62616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100494_ok,t100495_ok,t100496_ok,t100497_ok,t100498_ok]
  decide +kernel
def t62615 : CertTree := (.branch false t100489 [(2,t100490),(3,t100491),(6,t100492),(9,t100493)])
theorem t62615_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,9,4,0,2] [] [] t62615 = true := by
  dsimp only [t62615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100489_ok,t100490_ok,t100491_ok,t100492_ok,t100493_ok]
  decide +kernel
def t62614 : CertTree := (.branch false t100484 [(2,t100485),(3,t100486),(7,t100487),(9,t100488)])
theorem t62614_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,9,0,4,0,2] [] [] t62614 = true := by
  dsimp only [t62614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100484_ok,t100485_ok,t100486_ok,t100487_ok,t100488_ok]
  decide +kernel
def t62613 : CertTree := (.dual 10000 [(714,p 0x172d492e992730939439c834618830c2),(1429,p 0xb96a4933c739818c6)] [])
theorem t62613_ok : checkTreeNode 12 85 10 [1,6,0,9,3,5,0,0,4,0,2] [] [] t62613 = true := by
  decide +kernel
def t62612 : CertTree := (.branch false t100479 [(3,t100480),(6,t100481),(7,t100482),(9,t100483)])
theorem t62612_ok : checkTreeNode 12 85 10 [1,6,9,0,3,5,0,0,4,0,2] [] [] t62612 = true := by
  dsimp only [t62612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100479_ok,t100480_ok,t100481_ok,t100482_ok,t100483_ok]
  decide +kernel
def t62611 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t62611_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,0,4,0,2] [9] [] t62611 = true := by
  decide +kernel
def t62610 : CertTree := (.branch false t100474 [(1,t100475),(2,t100476),(5,t100477),(7,t100478)])
theorem t62610_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,6,0,4,7,2] [] [] t62610 = true := by
  dsimp only [t62610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100474_ok,t100475_ok,t100476_ok,t100477_ok,t100478_ok]
  decide +kernel
def t62609 : CertTree := (.branch false t100469 [(2,t100470),(5,t100471),(6,t100472),(7,t100473)])
theorem t62609_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,0,4,9,2] [] [] t62609 = true := by
  dsimp only [t62609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100469_ok,t100470_ok,t100471_ok,t100472_ok,t100473_ok]
  decide +kernel
def t62608 : CertTree := (.branch false t100464 [(2,t100465),(5,t100466),(6,t100467),(9,t100468)])
theorem t62608_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,9,4,0,2] [] [] t62608 = true := by
  dsimp only [t62608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100464_ok,t100465_ok,t100466_ok,t100467_ok,t100468_ok]
  decide +kernel
def t62607 : CertTree := (.branch false t100459 [(2,t100460),(5,t100461),(7,t100462),(9,t100463)])
theorem t62607_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,9,0,4,0,2] [] [] t62607 = true := by
  dsimp only [t62607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100459_ok,t100460_ok,t100461_ok,t100462_ok,t100463_ok]
  decide +kernel
def t62606 : CertTree := (.branch false t100454 [(2,t100455),(6,t100456),(7,t100457),(9,t100458)])
theorem t62606_ok : checkTreeNode 12 85 10 [1,6,0,5,3,9,0,0,4,0,2] [] [] t62606 = true := by
  dsimp only [t62606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100454_ok,t100455_ok,t100456_ok,t100457_ok,t100458_ok]
  decide +kernel
def t62605 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t62605_ok : checkTreeNode 12 85 10 [1,6,9,5,3,0,0,0,4,0,2] [] [] t62605 = true := by
  decide +kernel
def t62604 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t62604_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,0,4,0,2] [9] [] t62604 = true := by
  decide +kernel
def t62603 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62603_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,9,4,6,2] [] [] t62603 = true := by
  decide +kernel
def t62602 : CertTree := (.conflictDup 4 6 8 11)
theorem t62602_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,7,0,4,6,2] [] [] t62602 = true := by
  decide +kernel
def t62601 : CertTree := (.conflictDup 3 5 8 11)
theorem t62601_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,7,0,4,6,2] [] [] t62601 = true := by
  decide +kernel
def t62600 : CertTree := (.conflictDup 0 2 8 10)
theorem t62600_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,7,0,4,6,2] [] [] t62600 = true := by
  decide +kernel
def t62599 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62599_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,0,4,6,2] [9] [] t62599 = true := by
  decide +kernel
def t62598 : CertTree := (.conflictDup 0 3 8 10)
theorem t62598_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,6,4,9,2] [] [] t62598 = true := by
  decide +kernel
def t62597 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t62597_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,9,6,4,0,2] [] [] t62597 = true := by
  decide +kernel
def t62596 : CertTree := (.conflictDup 1 3 4 6)
theorem t62596_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,0,6,4,0,2] [] [] t62596 = true := by
  decide +kernel
def t62595 : CertTree := (.conflictDup 1 3 3 5)
theorem t62595_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,0,6,4,0,2] [] [] t62595 = true := by
  decide +kernel
def t62594 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62594_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,6,4,0,2] [9] [] t62594 = true := by
  decide +kernel
def t62593 : CertTree := (.conflictDup 0 3 8 10)
theorem t62593_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,0,4,9,2] [] [] t62593 = true := by
  decide +kernel
def t62592 : CertTree := (.conflictDup 0 3 7 9)
theorem t62592_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,9,4,0,2] [] [] t62592 = true := by
  decide +kernel
def t62591 : CertTree := (.conflictDup 1 3 4 6)
theorem t62591_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,6,0,4,0,2] [] [] t62591 = true := by
  decide +kernel
def t62590 : CertTree := (.conflictDup 1 3 3 5)
theorem t62590_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,6,0,4,0,2] [] [] t62590 = true := by
  decide +kernel
def t62589 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62589_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,0,4,0,2] [9] [] t62589 = true := by
  decide +kernel
def t62588 : CertTree := (.branch false t100449 [(3,t100450),(6,t100451),(7,t100452),(9,t100453)])
theorem t62588_ok : checkTreeNode 12 85 10 [1,7,5,0,3,6,0,0,4,0,2] [] [] t62588 = true := by
  dsimp only [t62588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100449_ok,t100450_ok,t100451_ok,t100452_ok,t100453_ok]
  decide +kernel
def t62587 : CertTree := (.conflictDup 1 3 9 11)
theorem t62587_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,8,0,4,9,2] [] [] t62587 = true := by
  decide +kernel
def t62586 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t62586_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,8,9,4,0,2] [] [] t62586 = true := by
  decide +kernel
def t62585 : CertTree := (.conflictDup 0 3 4 6)
theorem t62585_ok : checkTreeNode 12 85 10 [1,6,5,0,3,9,8,0,4,0,2] [] [] t62585 = true := by
  decide +kernel
def t62584 : CertTree := (.conflictDup 0 3 3 5)
theorem t62584_ok : checkTreeNode 12 85 10 [1,6,5,9,3,0,8,0,4,0,2] [] [] t62584 = true := by
  decide +kernel
def t62583 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62583_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,8,0,4,0,2] [9] [] t62583 = true := by
  decide +kernel
def t33366 : CertTree := (.branch false t62617 [(1,t62618),(3,t62619),(6,t62620),(9,t62621)])
theorem t33366_ok : checkTreeNode 12 85 9 [1,0,6,0,3,5,0,7,4,0,2] [] [] t33366 = true := by
  dsimp only [t33366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62617_ok,t62618_ok,t62619_ok,t62620_ok,t62621_ok]
  decide +kernel
def t33365 : CertTree := (.branch false t62611 [(2,t62612),(3,t62613),(6,t62614),(7,t62615),(9,t62616)])
theorem t33365_ok : checkTreeNode 12 85 9 [1,6,0,0,3,5,0,0,4,0,2] [] [] t33365 = true := by
  dsimp only [t33365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62611_ok,t62612_ok,t62613_ok,t62614_ok,t62615_ok,t62616_ok]
  decide +kernel
def t33364 : CertTree := (.advance 9 11 t62610)
theorem t33364_ok : checkTreeNode 12 85 9 [1,0,0,5,3,0,6,0,4,7,2] [] [] t33364 = true := by
  dsimp only [t33364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62610_ok]
  decide +kernel
def t33363 : CertTree := (.branch false t62604 [(2,t62605),(5,t62606),(6,t62607),(7,t62608),(9,t62609)])
theorem t33363_ok : checkTreeNode 12 85 9 [1,6,0,5,3,0,0,0,4,0,2] [] [] t33363 = true := by
  dsimp only [t33363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62604_ok,t62605_ok,t62606_ok,t62607_ok,t62608_ok,t62609_ok]
  decide +kernel
def t33362 : CertTree := (.branch false t62599 [(1,t62600),(3,t62601),(5,t62602),(7,t62603)])
theorem t33362_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,0,4,6,2] [] [] t33362 = true := by
  dsimp only [t33362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62599_ok,t62600_ok,t62601_ok,t62602_ok,t62603_ok]
  decide +kernel
def t33361 : CertTree := (.branch false t62594 [(3,t62595),(5,t62596),(6,t62597),(9,t62598)])
theorem t33361_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,0,6,4,0,2] [] [] t33361 = true := by
  dsimp only [t33361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62594_ok,t62595_ok,t62596_ok,t62597_ok,t62598_ok]
  decide +kernel
def t33360 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33360_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,6,8,4,7,2] [] [] t33360 = true := by
  decide +kernel
def t33359 : CertTree := (.conflictDup 4 6 8 10)
theorem t33359_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,6,0,4,7,2] [] [] t33359 = true := by
  decide +kernel
def t33358 : CertTree := (.conflictDup 2 4 8 11)
theorem t33358_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,6,0,4,7,2] [] [] t33358 = true := by
  decide +kernel
def t33357 : CertTree := (.conflictDup 0 2 9 11)
theorem t33357_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,6,0,4,7,2] [] [] t33357 = true := by
  decide +kernel
def t33356 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33356_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,6,0,4,7,2] [8] [] t33356 = true := by
  decide +kernel
def t33355 : CertTree := (.branch false t62589 [(3,t62590),(5,t62591),(7,t62592),(9,t62593)])
theorem t33355_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,6,0,4,0,2] [] [] t33355 = true := by
  dsimp only [t33355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62589_ok,t62590_ok,t62591_ok,t62592_ok,t62593_ok]
  decide +kernel
def t33354 : CertTree := (.dual 4 [(1,p 0x111ce60e728d10830e1882)] [])
theorem t33354_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,0,7,4,8,2] [] [] t33354 = true := by
  decide +kernel
def t33353 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t33353_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,8,7,4,0,2] [] [] t33353 = true := by
  decide +kernel
def t33352 : CertTree := (.conflictDup 3 5 7 9)
theorem t33352_ok : checkTreeNode 12 85 9 [1,0,5,8,3,6,0,7,4,0,2] [] [] t33352 = true := by
  decide +kernel
def t33351 : CertTree := (.conflictDup 0 2 4 6)
theorem t33351_ok : checkTreeNode 12 85 9 [1,8,5,0,3,6,0,7,4,0,2] [] [] t33351 = true := by
  decide +kernel
def t33350 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33350_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,0,7,4,0,2] [8] [] t33350 = true := by
  decide +kernel
def t33349 : CertTree := (.advance 4 6 t62588)
theorem t33349_ok : checkTreeNode 12 85 9 [1,7,5,0,3,6,0,0,4,0,2] [] [] t33349 = true := by
  dsimp only [t33349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62588_ok]
  decide +kernel
def t33348 : CertTree := (.conflictDup 0 3 8 10)
theorem t33348_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,0,4,8,2] [] [] t33348 = true := by
  decide +kernel
def t33347 : CertTree := (.conflictDup 0 3 7 9)
theorem t33347_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,8,4,0,2] [] [] t33347 = true := by
  decide +kernel
def t33346 : CertTree := (.branch false t62583 [(3,t62584),(5,t62585),(7,t62586),(9,t62587)])
theorem t33346_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,8,0,4,0,2] [] [] t33346 = true := by
  dsimp only [t33346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62583_ok,t62584_ok,t62585_ok,t62586_ok,t62587_ok]
  decide +kernel
def t33345 : CertTree := (.conflictDup 1 3 4 6)
theorem t33345_ok : checkTreeNode 12 85 9 [1,6,5,0,3,8,0,0,4,0,2] [] [] t33345 = true := by
  decide +kernel
def t33344 : CertTree := (.conflictDup 1 3 3 5)
theorem t33344_ok : checkTreeNode 12 85 9 [1,6,5,8,3,0,0,0,4,0,2] [] [] t33344 = true := by
  decide +kernel
def t33343 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t33343_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,0,4,0,2] [8] [] t33343 = true := by
  decide +kernel
def t16772 : CertTree := (.dual 10007 [(132,p 0x2e59cc2ce52279a3082),(789,p 0x2239cc1ce51a48e1882),(1053,p 0x1e39cc1ce51a48e1882),(658,p 0xf1ce61238a1082)] [])
theorem t16772_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,6,4,7,2] [] [] t16772 = true := by
  decide +kernel
def t16771 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t16771_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,7,6,4,0,2] [] [] t16771 = true := by
  decide +kernel
def t16770 : CertTree := (.conflictDup 3 5 7 9)
theorem t16770_ok : checkTreeNode 12 85 8 [1,0,0,7,3,5,0,6,4,0,2] [] [] t16770 = true := by
  decide +kernel
def t16769 : CertTree := (.dual 10000 [(667,p 0x172d4916a41324e612728d1883162882),(666,p 0x172d4916a41320e60e728d14830e1882),(334,p 0x172d490a1082),(666,p 0x294a0a1082)] [])
theorem t16769_ok : checkTreeNode 12 85 8 [1,0,7,0,3,5,0,6,4,0,2] [] [] t16769 = true := by
  decide +kernel
def t16768 : CertTree := (.conflictDup 0 2 4 6)
theorem t16768_ok : checkTreeNode 12 85 8 [1,7,0,0,3,5,0,6,4,0,2] [] [] t16768 = true := by
  decide +kernel
def t16767 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16767_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,6,4,0,2] [7] [] t16767 = true := by
  decide +kernel
def t16766 : CertTree := (.dual 10007 [(152,p 0x5d72ce616728f1c831a3082),(1060,p 0x5d11ce60e728d14830e1882),(152,p 0x54f1ce60e728d14830e1882),(909,p 0x133c739839ca14840e1882)] [])
theorem t16766_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,0,4,7,2] [] [] t16766 = true := by
  decide +kernel
def t16765 : CertTree := (.advance 4 6 t33366)
theorem t16765_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,7,4,0,2] [] [] t16765 = true := by
  dsimp only [t16765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33366_ok]
  decide +kernel
def t16764 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16764_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,7,0,4,0,2] [] [] t16764 = true := by
  decide +kernel
def t16763 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16763_ok : checkTreeNode 12 85 8 [1,0,6,7,3,5,0,0,4,0,2] [] [] t16763 = true := by
  decide +kernel
def t16762 : CertTree := (.conflictDup 0 2 4 6)
theorem t16762_ok : checkTreeNode 12 85 8 [1,7,6,0,3,5,0,0,4,0,2] [] [] t16762 = true := by
  decide +kernel
def t16761 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16761_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,0,4,0,2] [7] [] t16761 = true := by
  decide +kernel
def t16760 : CertTree := (.advance 4 6 t33365)
theorem t16760_ok : checkTreeNode 12 85 8 [1,6,0,0,3,5,0,0,4,0,2] [] [] t16760 = true := by
  dsimp only [t16760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33365_ok]
  decide +kernel
def t16759 : CertTree := (.advance 3 5 t33364)
theorem t16759_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,6,0,4,7,2] [] [] t16759 = true := by
  dsimp only [t16759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33364_ok]
  decide +kernel
def t16758 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16758_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,6,7,4,0,2] [] [] t16758 = true := by
  decide +kernel
def t16757 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16757_ok : checkTreeNode 12 85 8 [1,0,0,5,3,7,6,0,4,0,2] [] [] t16757 = true := by
  decide +kernel
def t16756 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16756_ok : checkTreeNode 12 85 8 [1,0,7,5,3,0,6,0,4,0,2] [] [] t16756 = true := by
  decide +kernel
def t16755 : CertTree := (.conflictDup 0 2 3 5)
theorem t16755_ok : checkTreeNode 12 85 8 [1,7,0,5,3,0,6,0,4,0,2] [] [] t16755 = true := by
  decide +kernel
def t16754 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16754_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,6,0,4,0,2] [7] [] t16754 = true := by
  decide +kernel
def t16753 : CertTree := (.advance 3 5 t33363)
theorem t16753_ok : checkTreeNode 12 85 8 [1,6,0,5,3,0,0,0,4,0,2] [] [] t16753 = true := by
  dsimp only [t16753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33363_ok]
  decide +kernel
def t16752 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16752_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,7,4,6,2] [] [] t16752 = true := by
  decide +kernel
def t16751 : CertTree := (.advance 9 11 t33362)
theorem t16751_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,0,4,6,2] [] [] t16751 = true := by
  dsimp only [t16751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33362_ok]
  decide +kernel
def t16750 : CertTree := (.conflictDup 4 6 8 10)
theorem t16750_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,0,4,6,2] [] [] t16750 = true := by
  decide +kernel
def t16749 : CertTree := (.conflictDup 2 4 8 11)
theorem t16749_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,0,4,6,2] [] [] t16749 = true := by
  decide +kernel
def t16748 : CertTree := (.conflictDup 0 2 9 11)
theorem t16748_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,0,4,6,2] [] [] t16748 = true := by
  decide +kernel
def t16747 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16747_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,0,4,6,2] [7] [] t16747 = true := by
  decide +kernel
def t16746 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16746_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,6,4,7,2] [] [] t16746 = true := by
  decide +kernel
def t16745 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16745_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,6,4,0,2] [] [] t16745 = true := by
  decide +kernel
def t16744 : CertTree := (.conflictDup 4 6 7 9)
theorem t16744_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,6,4,0,2] [] [] t16744 = true := by
  decide +kernel
def t16743 : CertTree := (.conflictDup 3 5 7 9)
theorem t16743_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,6,4,0,2] [] [] t16743 = true := by
  decide +kernel
def t16742 : CertTree := (.advance 0 2 t33361)
theorem t16742_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,6,4,0,2] [] [] t16742 = true := by
  dsimp only [t16742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33361_ok]
  decide +kernel
def t16741 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t16741_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,6,4,0,2] [7] [] t16741 = true := by
  decide +kernel
def t16740 : CertTree := (.branch false t33356 [(1,t33357),(3,t33358),(5,t33359),(7,t33360)])
theorem t16740_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,0,4,7,2] [] [] t16740 = true := by
  dsimp only [t16740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33356_ok,t33357_ok,t33358_ok,t33359_ok,t33360_ok]
  decide +kernel
def t16739 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16739_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,7,4,0,2] [] [] t16739 = true := by
  decide +kernel
def t16738 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16738_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,6,0,4,0,2] [] [] t16738 = true := by
  decide +kernel
def t16737 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16737_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,6,0,4,0,2] [] [] t16737 = true := by
  decide +kernel
def t16736 : CertTree := (.advance 0 2 t33355)
theorem t16736_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,6,0,4,0,2] [] [] t16736 = true := by
  dsimp only [t16736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33355_ok]
  decide +kernel
def t16735 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16735_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,0,4,0,2] [7] [] t16735 = true := by
  decide +kernel
def t16734 : CertTree := (.conflictDup 4 6 9 11)
theorem t16734_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,0,4,7,2] [] [] t16734 = true := by
  decide +kernel
def t16733 : CertTree := (.branch false t33350 [(1,t33351),(3,t33352),(6,t33353),(9,t33354)])
theorem t16733_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,7,4,0,2] [] [] t16733 = true := by
  dsimp only [t16733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33350_ok,t33351_ok,t33352_ok,t33353_ok,t33354_ok]
  decide +kernel
def t16732 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16732_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,7,0,4,0,2] [] [] t16732 = true := by
  decide +kernel
def t16731 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16731_ok : checkTreeNode 12 85 8 [1,0,5,7,3,6,0,0,4,0,2] [] [] t16731 = true := by
  decide +kernel
def t16730 : CertTree := (.advance 0 2 t33349)
theorem t16730_ok : checkTreeNode 12 85 8 [1,7,5,0,3,6,0,0,4,0,2] [] [] t16730 = true := by
  dsimp only [t16730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33349_ok]
  decide +kernel
def t16729 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16729_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,0,4,0,2] [7] [] t16729 = true := by
  decide +kernel
def t16728 : CertTree := (.branch false t33343 [(3,t33344),(5,t33345),(6,t33346),(7,t33347),(9,t33348)])
theorem t16728_ok : checkTreeNode 12 85 8 [1,6,5,0,3,0,0,0,4,0,2] [] [] t16728 = true := by
  dsimp only [t16728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33343_ok,t33344_ok,t33345_ok,t33346_ok,t33347_ok,t33348_ok]
  decide +kernel
def t7791 : CertTree := (.conflictDup 4 6 9 11)
theorem t7791_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,0,4,6,2] [] [] t7791 = true := by
  decide +kernel
def t7790 : CertTree := (.branch false t16767 [(1,t16768),(2,t16769),(3,t16770),(6,t16771),(9,t16772)])
theorem t7790_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,6,4,0,2] [] [] t7790 = true := by
  dsimp only [t7790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16767_ok,t16768_ok,t16769_ok,t16770_ok,t16771_ok,t16772_ok]
  decide +kernel
def t7789 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7789_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,6,0,4,0,2] [] [] t7789 = true := by
  decide +kernel
def t7788 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7788_ok : checkTreeNode 12 85 7 [1,0,0,6,3,5,0,0,4,0,2] [] [] t7788 = true := by
  decide +kernel
def t7787 : CertTree := (.branch false t16761 [(1,t16762),(3,t16763),(6,t16764),(7,t16765),(9,t16766)])
theorem t7787_ok : checkTreeNode 12 85 7 [1,0,6,0,3,5,0,0,4,0,2] [] [] t7787 = true := by
  dsimp only [t7787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16761_ok,t16762_ok,t16763_ok,t16764_ok,t16765_ok,t16766_ok]
  decide +kernel
def t7786 : CertTree := (.advance 0 2 t16760)
theorem t7786_ok : checkTreeNode 12 85 7 [1,6,0,0,3,5,0,0,4,0,2] [] [] t7786 = true := by
  dsimp only [t7786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16760_ok]
  decide +kernel
def t7785 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7785_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,0,4,0,2] [6] [] t7785 = true := by
  decide +kernel
def t7784 : CertTree := (.conflictDup 3 5 9 11)
theorem t7784_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,0,4,6,2] [] [] t7784 = true := by
  decide +kernel
def t7783 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7783_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,6,4,0,2] [] [] t7783 = true := by
  decide +kernel
def t7782 : CertTree := (.branch false t16754 [(1,t16755),(2,t16756),(5,t16757),(7,t16758),(9,t16759)])
theorem t7782_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,6,0,4,0,2] [] [] t7782 = true := by
  dsimp only [t7782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16754_ok,t16755_ok,t16756_ok,t16757_ok,t16758_ok,t16759_ok]
  decide +kernel
def t7781 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7781_ok : checkTreeNode 12 85 7 [1,0,0,5,3,6,0,0,4,0,2] [] [] t7781 = true := by
  decide +kernel
def t7780 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7780_ok : checkTreeNode 12 85 7 [1,0,6,5,3,0,0,0,4,0,2] [] [] t7780 = true := by
  decide +kernel
def t7779 : CertTree := (.advance 0 2 t16753)
theorem t7779_ok : checkTreeNode 12 85 7 [1,6,0,5,3,0,0,0,4,0,2] [] [] t7779 = true := by
  dsimp only [t7779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16753_ok]
  decide +kernel
def t7778 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7778_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,0,4,0,2] [6] [] t7778 = true := by
  decide +kernel
def t7777 : CertTree := (.branch false t16747 [(1,t16748),(3,t16749),(5,t16750),(6,t16751),(7,t16752)])
theorem t7777_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,4,6,2] [] [] t7777 = true := by
  dsimp only [t7777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16747_ok,t16748_ok,t16749_ok,t16750_ok,t16751_ok,t16752_ok]
  decide +kernel
def t7776 : CertTree := (.branch false t16741 [(1,t16742),(3,t16743),(5,t16744),(6,t16745),(9,t16746)])
theorem t7776_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,6,4,0,2] [] [] t7776 = true := by
  dsimp only [t7776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16741_ok,t16742_ok,t16743_ok,t16744_ok,t16745_ok,t16746_ok]
  decide +kernel
def t7775 : CertTree := (.branch false t16735 [(1,t16736),(3,t16737),(5,t16738),(7,t16739),(9,t16740)])
theorem t7775_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,6,0,4,0,2] [] [] t7775 = true := by
  dsimp only [t7775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16735_ok,t16736_ok,t16737_ok,t16738_ok,t16739_ok,t16740_ok]
  decide +kernel
def t7774 : CertTree := (.branch false t16729 [(1,t16730),(3,t16731),(6,t16732),(7,t16733),(9,t16734)])
theorem t7774_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,0,0,4,0,2] [] [] t7774 = true := by
  dsimp only [t7774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16729_ok,t16730_ok,t16731_ok,t16732_ok,t16733_ok,t16734_ok]
  decide +kernel
def t7773 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7773_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,0,0,4,0,2] [] [] t7773 = true := by
  decide +kernel
def t7772 : CertTree := (.advance 0 2 t16728)
theorem t7772_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,0,0,4,0,2] [] [] t7772 = true := by
  dsimp only [t7772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16728_ok]
  decide +kernel
def t7771 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t7771_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,4,0,2] [6] [] t7771 = true := by
  decide +kernel
def t2998 : CertTree := (.branch false t7785 [(1,t7786),(2,t7787),(3,t7788),(6,t7789),(7,t7790),(9,t7791)])
theorem t2998_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,0,4,0,2] [] [] t2998 = true := by
  dsimp only [t2998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7785_ok,t7786_ok,t7787_ok,t7788_ok,t7789_ok,t7790_ok,t7791_ok]
  decide +kernel
def t2997 : CertTree := (.branch false t7778 [(1,t7779),(2,t7780),(5,t7781),(6,t7782),(7,t7783),(9,t7784)])
theorem t2997_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,0,4,0,2] [] [] t2997 = true := by
  dsimp only [t2997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7778_ok,t7779_ok,t7780_ok,t7781_ok,t7782_ok,t7783_ok,t7784_ok]
  decide +kernel
def t2996 : CertTree := (.branch false t7771 [(1,t7772),(3,t7773),(5,t7774),(6,t7775),(7,t7776),(9,t7777)])
theorem t2996_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,0,4,0,2] [] [] t2996 = true := by
  dsimp only [t2996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7771_ok,t7772_ok,t7773_ok,t7774_ok,t7775_ok,t7776_ok,t7777_ok]
  decide +kernel
end Pure12L85
