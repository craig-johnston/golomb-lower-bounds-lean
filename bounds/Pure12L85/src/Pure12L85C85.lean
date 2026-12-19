import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203337 : CertTree := (.conflictDup 1 3 7 9)
theorem t203337_ok : checkTreeNode 12 85 15 [1,9,11,12,3,0,4,14,6,2,5] [] [] t203337 = true := by
  decide +kernel
def t203336 : CertTree := (.conflictDup 0 3 4 7)
theorem t203336_ok : checkTreeNode 12 85 15 [1,9,11,12,3,14,4,0,6,2,5] [] [] t203336 = true := by
  decide +kernel
def t203335 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203335_ok : checkTreeNode 12 85 15 [1,9,11,12,3,0,4,0,6,2,5] [14] [] t203335 = true := by
  decide +kernel
def t190610 : CertTree := (.branch false t203335 [(5,t203336),(7,t203337)])
theorem t190610_ok : checkTreeNode 12 85 14 [1,9,11,12,3,0,4,0,6,2,5] [] [] t190610 = true := by
  dsimp only [t190610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203335_ok,t203336_ok,t203337_ok]
  decide +kernel
def t165372 : CertTree := (.conflictDup 0 3 7 9)
theorem t165372_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,0,4,12,2,5] [] [] t165372 = true := by
  decide +kernel
def t165371 : CertTree := (.conflictDup 0 3 6 8)
theorem t165371_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,12,4,0,2,5] [] [] t165371 = true := by
  decide +kernel
def t165370 : CertTree := (.conflictDup 1 3 3 5)
theorem t165370_ok : checkTreeNode 12 85 13 [1,9,6,12,3,8,0,4,0,2,5] [] [] t165370 = true := by
  decide +kernel
def t165369 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165369_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,0,4,0,2,5] [12] [] t165369 = true := by
  decide +kernel
def t165368 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t165368_ok : checkTreeNode 12 85 13 [1,9,0,11,3,0,4,12,6,2,5] [] [] t165368 = true := by
  decide +kernel
def t165367 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t165367_ok : checkTreeNode 12 85 13 [1,9,0,11,3,12,4,0,6,2,5] [] [] t165367 = true := by
  decide +kernel
def t165366 : CertTree := (.dual 9 [(1,p 0x2e5a0e4473143988),(2,p 0x318c)] [])
theorem t165366_ok : checkTreeNode 12 85 13 [1,9,12,11,3,0,4,0,6,2,5] [] [] t165366 = true := by
  decide +kernel
def t165365 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165365_ok : checkTreeNode 12 85 13 [1,9,0,11,3,0,4,0,6,2,5] [12] [] t165365 = true := by
  decide +kernel
def t165364 : CertTree := (.conflictDup 1 3 7 10)
theorem t165364_ok : checkTreeNode 12 85 13 [1,9,11,0,3,0,4,12,6,2,5] [] [] t165364 = true := by
  decide +kernel
def t165363 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t165363_ok : checkTreeNode 12 85 13 [1,9,11,0,3,12,4,0,6,2,5] [] [] t165363 = true := by
  decide +kernel
def t165362 : CertTree := (.advance 8 11 t190610)
theorem t165362_ok : checkTreeNode 12 85 13 [1,9,11,12,3,0,4,0,6,2,5] [] [] t165362 = true := by
  dsimp only [t165362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190610_ok]
  decide +kernel
def t165361 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165361_ok : checkTreeNode 12 85 13 [1,9,11,0,3,0,4,0,6,2,5] [12] [] t165361 = true := by
  decide +kernel
def t128786 : CertTree := (.branch false t165369 [(3,t165370),(6,t165371),(8,t165372)])
theorem t128786_ok : checkTreeNode 12 85 12 [1,9,6,0,3,8,0,4,0,2,5] [] [] t128786 = true := by
  dsimp only [t128786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165369_ok,t165370_ok,t165371_ok,t165372_ok]
  decide +kernel
def t128785 : CertTree := (.conflictDup 4 6 8 10)
theorem t128785_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,0,4,11,2,5] [] [] t128785 = true := by
  decide +kernel
def t128784 : CertTree := (.conflictDup 0 3 6 8)
theorem t128784_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,11,4,0,2,5] [] [] t128784 = true := by
  decide +kernel
def t128783 : CertTree := (.conflictDup 1 3 3 5)
theorem t128783_ok : checkTreeNode 12 85 12 [1,8,6,11,3,10,0,4,0,2,5] [] [] t128783 = true := by
  decide +kernel
def t128782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128782_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,0,4,0,2,5] [11] [] t128782 = true := by
  decide +kernel
def t128781 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t128781_ok : checkTreeNode 12 85 12 [1,9,0,0,3,0,4,11,6,2,5] [] [] t128781 = true := by
  decide +kernel
def t128780 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t128780_ok : checkTreeNode 12 85 12 [1,9,0,0,3,11,4,0,6,2,5] [] [] t128780 = true := by
  decide +kernel
def t128779 : CertTree := (.branch false t165365 [(2,t165366),(5,t165367),(7,t165368)])
theorem t128779_ok : checkTreeNode 12 85 12 [1,9,0,11,3,0,4,0,6,2,5] [] [] t128779 = true := by
  dsimp only [t128779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165365_ok,t165366_ok,t165367_ok,t165368_ok]
  decide +kernel
def t128778 : CertTree := (.branch false t165361 [(3,t165362),(5,t165363),(7,t165364)])
theorem t128778_ok : checkTreeNode 12 85 12 [1,9,11,0,3,0,4,0,6,2,5] [] [] t128778 = true := by
  dsimp only [t128778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165361_ok,t165362_ok,t165363_ok,t165364_ok]
  decide +kernel
def t128777 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t128777_ok : checkTreeNode 12 85 12 [1,9,0,0,3,0,4,0,6,2,5] [11] [] t128777 = true := by
  decide +kernel
def t128776 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t128776_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,4,8,11,2,5] [] [] t128776 = true := by
  decide +kernel
def t128775 : CertTree := (.conflictDup 1 3 5 7)
theorem t128775_ok : checkTreeNode 12 85 12 [1,9,6,0,3,11,4,8,0,2,5] [] [] t128775 = true := by
  decide +kernel
def t128774 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062873103986),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t128774_ok : checkTreeNode 12 85 12 [1,9,6,11,3,0,4,8,0,2,5] [] [] t128774 = true := by
  decide +kernel
def t128773 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128773_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,4,8,0,2,5] [11] [] t128773 = true := by
  decide +kernel
def t128772 : CertTree := (.conflictDup 0 3 6 8)
theorem t128772_ok : checkTreeNode 12 85 12 [1,8,6,0,3,0,4,11,10,2,5] [] [] t128772 = true := by
  decide +kernel
def t128771 : CertTree := (.conflictDup 0 3 5 7)
theorem t128771_ok : checkTreeNode 12 85 12 [1,8,6,0,3,11,4,0,10,2,5] [] [] t128771 = true := by
  decide +kernel
def t128770 : CertTree := (.conflictDup 2 4 8 11)
theorem t128770_ok : checkTreeNode 12 85 12 [1,8,6,11,3,0,4,0,10,2,5] [] [] t128770 = true := by
  decide +kernel
def t128769 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t128769_ok : checkTreeNode 12 85 12 [1,8,6,0,3,0,4,0,10,2,5] [11] [] t128769 = true := by
  decide +kernel
def t91378 : CertTree := (.advance 4 6 t128786)
theorem t91378_ok : checkTreeNode 12 85 11 [1,9,6,0,3,8,0,4,0,2,5] [] [] t91378 = true := by
  dsimp only [t91378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128786_ok]
  decide +kernel
def t91377 : CertTree := (.conflictDup 1 3 7 9)
theorem t91377_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,0,4,10,2,5] [] [] t91377 = true := by
  decide +kernel
def t91376 : CertTree := (.conflictDup 1 3 6 8)
theorem t91376_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,10,4,0,2,5] [] [] t91376 = true := by
  decide +kernel
def t91375 : CertTree := (.branch false t128782 [(3,t128783),(6,t128784),(8,t128785)])
theorem t91375_ok : checkTreeNode 12 85 11 [1,8,6,0,3,10,0,4,0,2,5] [] [] t91375 = true := by
  dsimp only [t91375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128782_ok,t128783_ok,t128784_ok,t128785_ok]
  decide +kernel
def t91374 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t91374_ok : checkTreeNode 12 85 11 [1,8,6,10,3,0,0,4,0,2,5] [] [] t91374 = true := by
  decide +kernel
def t91373 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91373_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,0,4,0,2,5] [10] [] t91373 = true := by
  decide +kernel
def t91372 : CertTree := (.branch false t128777 [(2,t128778),(3,t128779),(5,t128780),(7,t128781)])
theorem t91372_ok : checkTreeNode 12 85 11 [1,9,0,0,3,0,4,0,6,2,5] [] [] t91372 = true := by
  dsimp only [t91372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128777_ok,t128778_ok,t128779_ok,t128780_ok,t128781_ok]
  decide +kernel
def t91371 : CertTree := (.branch false t128773 [(3,t128774),(5,t128775),(8,t128776)])
theorem t91371_ok : checkTreeNode 12 85 11 [1,9,6,0,3,0,4,8,0,2,5] [] [] t91371 = true := by
  dsimp only [t91371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128773_ok,t128774_ok,t128775_ok,t128776_ok]
  decide +kernel
def t91370 : CertTree := (.branch false t128769 [(3,t128770),(5,t128771),(7,t128772)])
theorem t91370_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,0,10,2,5] [] [] t91370 = true := by
  dsimp only [t91370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128769_ok,t128770_ok,t128771_ok,t128772_ok]
  decide +kernel
def t91369 : CertTree := (.conflictDup 1 3 6 8)
theorem t91369_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,10,0,2,5] [] [] t91369 = true := by
  decide +kernel
def t91368 : CertTree := (.conflictDup 1 3 5 7)
theorem t91368_ok : checkTreeNode 12 85 11 [1,8,6,0,3,10,4,0,0,2,5] [] [] t91368 = true := by
  decide +kernel
def t91367 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t91367_ok : checkTreeNode 12 85 11 [1,8,6,10,3,0,4,0,0,2,5] [] [] t91367 = true := by
  decide +kernel
def t91366 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91366_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,0,0,2,5] [10] [] t91366 = true := by
  decide +kernel
def t55012 : CertTree := (.conflictDup 4 6 8 10)
theorem t55012_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,0,4,9,2,5] [] [] t55012 = true := by
  decide +kernel
def t55011 : CertTree := (.dual 9995 [(333,p 0x5cb4a05a4e2d2616929120831e3882),(1000,p 0xb94940b14830e1882)] [])
theorem t55011_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,9,4,0,2,5] [] [] t55011 = true := by
  decide +kernel
def t55010 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55010_ok : checkTreeNode 12 85 10 [1,0,6,9,3,8,0,4,0,2,5] [] [] t55010 = true := by
  decide +kernel
def t55009 : CertTree := (.advance 0 2 t91378)
theorem t55009_ok : checkTreeNode 12 85 10 [1,9,6,0,3,8,0,4,0,2,5] [] [] t55009 = true := by
  dsimp only [t55009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91378_ok]
  decide +kernel
def t55008 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55008_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,0,4,0,2,5] [9] [] t55008 = true := by
  decide +kernel
def t55007 : CertTree := (.branch false t91373 [(3,t91374),(5,t91375),(6,t91376),(8,t91377)])
theorem t55007_ok : checkTreeNode 12 85 10 [1,8,6,0,3,0,0,4,0,2,5] [] [] t55007 = true := by
  dsimp only [t55007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91373_ok,t91374_ok,t91375_ok,t91376_ok,t91377_ok]
  decide +kernel
def t55006 : CertTree := (.conflictDup 6 8 8 11)
theorem t55006_ok : checkTreeNode 12 85 10 [1,0,0,0,3,0,4,9,6,2,5] [] [] t55006 = true := by
  decide +kernel
def t55005 : CertTree := (.conflictDup 5 7 8 11)
theorem t55005_ok : checkTreeNode 12 85 10 [1,0,0,0,3,9,4,0,6,2,5] [] [] t55005 = true := by
  decide +kernel
def t55004 : CertTree := (.dual 11 [(1,p 0x5cb41c99062873106962882),(1,p 0x631838a1082)] [])
theorem t55004_ok : checkTreeNode 12 85 10 [1,0,0,9,3,0,4,0,6,2,5] [] [] t55004 = true := by
  decide +kernel
def t55003 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t55003_ok : checkTreeNode 12 85 10 [1,0,9,0,3,0,4,0,6,2,5] [] [] t55003 = true := by
  decide +kernel
def t55002 : CertTree := (.advance 0 2 t91372)
theorem t55002_ok : checkTreeNode 12 85 10 [1,9,0,0,3,0,4,0,6,2,5] [] [] t55002 = true := by
  dsimp only [t55002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91372_ok]
  decide +kernel
def t55001 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55001_ok : checkTreeNode 12 85 10 [1,0,0,0,3,0,4,0,6,2,5] [9] [] t55001 = true := by
  decide +kernel
def t55000 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55000_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,8,9,2,5] [] [] t55000 = true := by
  decide +kernel
def t54999 : CertTree := (.conflictDup 4 6 6 8)
theorem t54999_ok : checkTreeNode 12 85 10 [1,0,6,0,3,9,4,8,0,2,5] [] [] t54999 = true := by
  decide +kernel
def t54998 : CertTree := (.conflictDup 3 5 6 8)
theorem t54998_ok : checkTreeNode 12 85 10 [1,0,6,9,3,0,4,8,0,2,5] [] [] t54998 = true := by
  decide +kernel
def t54997 : CertTree := (.advance 0 2 t91371)
theorem t54997_ok : checkTreeNode 12 85 10 [1,9,6,0,3,0,4,8,0,2,5] [] [] t54997 = true := by
  dsimp only [t54997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91371_ok]
  decide +kernel
def t54996 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54996_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,8,0,2,5] [9] [] t54996 = true := by
  decide +kernel
def t54995 : CertTree := (.branch false t91366 [(3,t91367),(5,t91368),(7,t91369),(8,t91370)])
theorem t54995_ok : checkTreeNode 12 85 10 [1,8,6,0,3,0,4,0,0,2,5] [] [] t54995 = true := by
  dsimp only [t54995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91366_ok,t91367_ok,t91368_ok,t91369_ok,t91370_ok]
  decide +kernel
def t29368 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29368_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,4,8,2,5] [] [] t29368 = true := by
  decide +kernel
def t29367 : CertTree := (.dual 10001 [(192,p 0xb96940b49c990628f1883162882),(385,p 0xb96940b49c890628d1883162882),(577,p 0xb96940a49c890628d1483122082),(961,p 0x18c60a1082)] [])
theorem t29367_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,8,4,0,2,5] [] [] t29367 = true := by
  decide +kernel
def t29366 : CertTree := (.branch false t55008 [(1,t55009),(3,t55010),(6,t55011),(8,t55012)])
theorem t29366_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,0,4,0,2,5] [] [] t29366 = true := by
  dsimp only [t29366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55008_ok,t55009_ok,t55010_ok,t55011_ok,t55012_ok]
  decide +kernel
def t29365 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29365_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,0,4,0,2,5] [] [] t29365 = true := by
  decide +kernel
def t29364 : CertTree := (.advance 0 2 t55007)
theorem t29364_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,0,4,0,2,5] [] [] t29364 = true := by
  dsimp only [t29364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55007_ok]
  decide +kernel
def t29363 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29363_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,4,0,2,5] [8] [] t29363 = true := by
  decide +kernel
def t29362 : CertTree := (.branch false t55001 [(1,t55002),(2,t55003),(3,t55004),(5,t55005),(7,t55006)])
theorem t29362_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,4,0,6,2,5] [] [] t29362 = true := by
  dsimp only [t29362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55001_ok,t55002_ok,t55003_ok,t55004_ok,t55005_ok,t55006_ok]
  decide +kernel
def t29361 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t29361_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,0,8,2,5] [] [] t29361 = true := by
  decide +kernel
def t29360 : CertTree := (.branch false t54996 [(1,t54997),(3,t54998),(5,t54999),(8,t55000)])
theorem t29360_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,8,0,2,5] [] [] t29360 = true := by
  dsimp only [t29360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54996_ok,t54997_ok,t54998_ok,t54999_ok,t55000_ok]
  decide +kernel
def t29359 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29359_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,4,0,0,2,5] [] [] t29359 = true := by
  decide +kernel
def t29358 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29358_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,4,0,0,2,5] [] [] t29358 = true := by
  decide +kernel
def t29357 : CertTree := (.advance 0 2 t54995)
theorem t29357_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,4,0,0,2,5] [] [] t29357 = true := by
  dsimp only [t29357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54995_ok]
  decide +kernel
def t29356 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29356_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,0,0,2,5] [8] [] t29356 = true := by
  decide +kernel
def t14938 : CertTree := (.branch false t29363 [(1,t29364),(3,t29365),(5,t29366),(6,t29367),(8,t29368)])
theorem t14938_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,0,4,0,2,5] [] [] t14938 = true := by
  dsimp only [t14938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29363_ok,t29364_ok,t29365_ok,t29366_ok,t29367_ok,t29368_ok]
  decide +kernel
def t14937 : CertTree := (.advance 8 10 t29362)
theorem t14937_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,0,6,2,5] [] [] t14937 = true := by
  dsimp only [t14937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29362_ok]
  decide +kernel
def t14936 : CertTree := (.branch false t29356 [(1,t29357),(3,t29358),(5,t29359),(7,t29360),(8,t29361)])
theorem t14936_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,0,0,2,5] [] [] t14936 = true := by
  dsimp only [t14936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29356_ok,t29357_ok,t29358_ok,t29359_ok,t29360_ok,t29361_ok]
  decide +kernel
def t14935 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14935_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,7,2,6] [] [] t14935 = true := by
  decide +kernel
def t14934 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t14934_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,7,0,2,6] [] [] t14934 = true := by
  decide +kernel
def t14933 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d061682951c831e3882),(1153,p 0xba2420e14840e1882),(385,p 0x421010840a1082)] [])
theorem t14933_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,4,0,0,2,6] [] [] t14933 = true := by
  decide +kernel
def t14932 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t14932_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,4,0,0,2,6] [] [] t14932 = true := by
  decide +kernel
def t14931 : CertTree := (.conflictDup 0 2 9 11)
theorem t14931_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,4,0,0,2,6] [] [] t14931 = true := by
  decide +kernel
def t14930 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14930_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,0,2,6] [7] [] t14930 = true := by
  decide +kernel
def t7012 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7012_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,6,2,5] [] [] t7012 = true := by
  decide +kernel
def t7011 : CertTree := (.dual 10003 [(526,p 0x172d2816939320c51e6962882),(527,p 0x172d2816939120c51a5922082),(526,p 0x18c61238a1082),(526,p 0x631838a1082),(263,p 0xa1082)] [])
theorem t7011_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,4,0,2,5] [] [] t7011 = true := by
  decide +kernel
def t7010 : CertTree := (.dual 10003 [(556,p 0x172d282241cc20e51a6922082),(1111,p 0x172d282241cc20e51a58e1882),(1111,p 0xa1082)] [])
theorem t7010_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,4,0,2,5] [] [] t7010 = true := by
  decide +kernel
def t7009 : CertTree := (.dual 10004 [(488,p 0x172d282e99062873106962882),(488,p 0x172d282a89062873106962882),(244,p 0x1729281e68c628631038a1082),(853,p 0xa1082)] [])
theorem t7009_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,4,0,2,5] [] [] t7009 = true := by
  decide +kernel
def t7008 : CertTree := (.advance 9 11 t14938)
theorem t7008_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,4,0,2,5] [] [] t7008 = true := by
  dsimp only [t7008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14938_ok]
  decide +kernel
def t7007 : CertTree := (.conflictDup 0 2 9 11)
theorem t7007_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,4,0,2,5] [] [] t7007 = true := by
  decide +kernel
def t7006 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7006_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,0,2,5] [6] [] t7006 = true := by
  decide +kernel
def t7005 : CertTree := (.advance 9 11 t14937)
theorem t7005_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,6,2,5] [] [] t7005 = true := by
  dsimp only [t7005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14937_ok]
  decide +kernel
def t7004 : CertTree := (.dual 10003 [(526,p 0x172d2816939320c51e6962882),(527,p 0x172d2816939120c51a5922082),(526,p 0x18c61238a1082),(526,p 0x631838a1082),(263,p 0xa1082)] [])
theorem t7004_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,6,0,2,5] [] [] t7004 = true := by
  decide +kernel
def t7003 : CertTree := (.dual 10000 [(106,p 0x175cb41c5a0c2d052289e3882),(639,p 0x175cb41c420c21051e5962882),(851,p 0x5d121071638e1882),(106,p 0x25290a1082)] [])
theorem t7003_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,4,0,0,2,5] [] [] t7003 = true := by
  decide +kernel
def t7002 : CertTree := (.dual 400 [(2,p 0x175cb41cb96628a31079e3882),(8,p 0x175cb41c99062873106962882),(29,p 0x175ca41c89062873106962882),(13,p 0x2a421018c60a1082),(14,p 0x29290a1082),(13,p 0xa1082)] [])
theorem t7002_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,4,0,0,2,5] [] [] t7002 = true := by
  decide +kernel
def t7001 : CertTree := (.advance 9 11 t14936)
theorem t7001_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,4,0,0,2,5] [] [] t7001 = true := by
  dsimp only [t7001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14936_ok]
  decide +kernel
def t7000 : CertTree := (.conflictDup 0 2 9 11)
theorem t7000_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,4,0,0,2,5] [] [] t7000 = true := by
  decide +kernel
def t6999 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6999_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,0,2,5] [6] [] t6999 = true := by
  decide +kernel
def t6998 : CertTree := (.branch false t14930 [(1,t14931),(3,t14932),(5,t14933),(7,t14934),(8,t14935)])
theorem t6998_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,0,2,6] [] [] t6998 = true := by
  dsimp only [t6998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14930_ok,t14931_ok,t14932_ok,t14933_ok,t14934_ok,t14935_ok]
  decide +kernel
def t6997 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f1883162882),(1,p 0x172d6a16b49121071e318a14840e1882)] [])
theorem t6997_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,6,2,0] [] [] t6997 = true := by
  decide +kernel
def t6996 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c990628f1883162882),(181,p 0x5cb5a8b96940b49c990628b1483162882),(115,p 0x5cb5a8b96940b49c990628b1483122082),(181,p 0x5cb5a8b96940b49c890628b1483122082),(148,p 0x2e5ad4252910630910830e1882),(148,p 0x5cb5a8418c10840e1882),(543,p 0x5cb5a8318c10840a1082),(148,p 0x2e5ad418c60a1082)] [])
theorem t6996_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,6,0,2,0] [] [] t6996 = true := by
  decide +kernel
def t6995 : CertTree := (.dual 9998 [(294,p 0x5cb5a8bae5a0e29061482911c831a3082),(294,p 0x5cb5a8bae520e250612828f18831a3082),(294,p 0x5cb5a8ba6420e18840e1882),(294,p 0x172d6a2e4a1018840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t6995_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,4,0,0,2,0] [] [] t6995 = true := by
  decide +kernel
def t6994 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t6994_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,4,0,0,2,0] [] [] t6994 = true := by
  decide +kernel
def t6993 : CertTree := (.dual 10000 [(833,p 0x5cb5a8bae5a0e44831478a41852082902),(834,p 0x5cb5a8ba2420e3c73142908)] [])
theorem t6993_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,4,0,0,2,0] [] [] t6993 = true := by
  decide +kernel
def t6992 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t6992_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,0,2,0] [6] [] t6992 = true := by
  decide +kernel
def t2685 : CertTree := (.branch false t7006 [(1,t7007),(2,t7008),(3,t7009),(5,t7010),(6,t7011),(8,t7012)])
theorem t2685_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,0,2,5] [] [] t2685 = true := by
  dsimp only [t2685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7006_ok,t7007_ok,t7008_ok,t7009_ok,t7010_ok,t7011_ok,t7012_ok]
  decide +kernel
def t2684 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2684_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,5,2,0] [] [] t2684 = true := by
  decide +kernel
def t2683 : CertTree := (.dual 10004 [(870,p 0xb96b5172d2816939320c51e6962882),(217,p 0xb96b517292812939120c51638e1882),(652,p 0x5cb5a838a1082)] [])
theorem t2683_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,4,0,2,0] [] [] t2683 = true := by
  decide +kernel
def t2682 : CertTree := (.dual 9999 [(458,p 0xb96b5172d282e59cc2ce52269a3082),(108,p 0xb96b5172d282a41cc20e52269a3082),(377,p 0x5cb5a8b9694111ce61a58e1882),(95,p 0x172d6a1638a1082),(1226,p 0x5cb5a838a1082),(94,p 0x172d6a0a1082)] [])
theorem t2682_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,4,0,2,0] [] [] t2682 = true := by
  decide +kernel
def t2681 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2681_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,4,0,2,0] [] [] t2681 = true := by
  decide +kernel
def t2680 : CertTree := (.dual 100 [(1,p 0xb96b5172d282e890628d1883162882),(7,p 0xb96b5172d282a890628d1883162882),(1,p 0xb96b5172d282a890628b1483162882),(4,p 0xb96b5172d2822890628b10830e1882),(3,p 0x5cb5a84a523cd18c50e1882)] [])
theorem t2680_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,4,0,2,0] [] [] t2680 = true := by
  decide +kernel
def t2679 : CertTree := (.dual 10001 [(417,p 0xb96b5172d282a890628d34518828c2),(833,p 0xb96b5172d282a890628d2c418820c2),(833,p 0xb5ac318c),(4167,p 0x5ad6)] [])
theorem t2679_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,4,0,2,0] [] [] t2679 = true := by
  decide +kernel
def t2678 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2678_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,0,2,0] [5] [] t2678 = true := by
  decide +kernel
def t2677 : CertTree := (.branch false t6999 [(1,t7000),(2,t7001),(3,t7002),(5,t7003),(7,t7004),(8,t7005)])
theorem t2677_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,0,2,5] [] [] t2677 = true := by
  dsimp only [t2677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6999_ok,t7000_ok,t7001_ok,t7002_ok,t7003_ok,t7004_ok,t7005_ok]
  decide +kernel
def t2676 : CertTree := (.dual 10002 [(1667,p 0xb96b50b5a4a94838f1cc51a58e1882),(833,p 0x5cb5a85ad218c61638a1082),(833,p 0xb96b50631838a1082)] [])
theorem t2676_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,5,2,0] [] [] t2676 = true := by
  decide +kernel
def t2675 : CertTree := (.dual 10004 [(870,p 0xb96b5172d2816939320c51e6962882),(217,p 0xb96b517292812939120c51638e1882),(652,p 0x5cb5a838a1082)] [])
theorem t2675_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,5,0,2,0] [] [] t2675 = true := by
  decide +kernel
def t2674 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2674_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,4,0,0,2,0] [] [] t2674 = true := by
  decide +kernel
def t2673 : CertTree := (.dual 10000 [(837,p 0xb96b5175cb41c99062873106962882),(44,p 0xb96b51754a41c78e62873105962882),(176,p 0xb96b5174c841c78e62873105922082),(309,p 0x5cb5a8525218c60a1082)] [])
theorem t2673_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,4,0,0,2,0] [] [] t2673 = true := by
  decide +kernel
def t2672 : CertTree := (.branch false t6992 [(1,t6993),(3,t6994),(5,t6995),(7,t6996),(8,t6997),(10,t6998)])
theorem t2672_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,4,0,0,2,0] [] [] t2672 = true := by
  dsimp only [t2672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6992_ok,t6993_ok,t6994_ok,t6995_ok,t6996_ok,t6997_ok,t6998_ok]
  decide +kernel
def t2671 : CertTree := (.dual 10000 [(833,p 0xb96b5175cb41c890628f2c518828c2),(834,p 0xb96b51744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t2671_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,4,0,0,2,0] [] [] t2671 = true := by
  decide +kernel
def t2670 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2670_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,0,2,0] [5] [] t2670 = true := by
  decide +kernel
def t820 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75c939889e6962882),(1,p 0x2e5ad45d74c839879a5922082),(2,p 0x2e5ad45d744839879a4922082),(3,p 0x2e5ad45d144739869638e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t820_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,0,2,0] [4] [] t820 = true := by
  decide +kernel
def t818 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t818_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,4,2,0] [] [] t818 = true := by
  decide +kernel
def t817 : CertTree := (.branch false t2678 [(1,t2679),(2,t2680),(3,t2681),(5,t2682),(6,t2683),(8,t2684),(10,t2685)])
theorem t817_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,4,0,2,0] [] [] t817 = true := by
  dsimp only [t817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2678_ok,t2679_ok,t2680_ok,t2681_ok,t2682_ok,t2683_ok,t2684_ok,t2685_ok]
  decide +kernel
def t816 : CertTree := (.branch false t2670 [(1,t2671),(2,t2672),(3,t2673),(5,t2674),(7,t2675),(8,t2676),(10,t2677)])
theorem t816_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,4,0,0,2,0] [] [] t816 = true := by
  dsimp only [t816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2670_ok,t2671_ok,t2672_ok,t2673_ok,t2674_ok,t2675_ok,t2676_ok,t2677_ok]
  decide +kernel
end Pure12L85
