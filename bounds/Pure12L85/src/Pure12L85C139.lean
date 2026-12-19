import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t43325 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43325_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,5,7,6] [] [] t43325 = true := by
  decide +kernel
def t43324 : CertTree := (.conflictDup 4 6 9 11)
theorem t43324_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,5,7,6] [] [] t43324 = true := by
  decide +kernel
def t43323 : CertTree := (.conflictDup 3 5 9 11)
theorem t43323_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,5,7,6] [] [] t43323 = true := by
  decide +kernel
def t43322 : CertTree := (.conflictDup 0 3 8 10)
theorem t43322_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,5,7,6] [] [] t43322 = true := by
  decide +kernel
def t43321 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43321_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,5,7,6] [9] [] t43321 = true := by
  decide +kernel
def t43320 : CertTree := (.conflictDup 7 9 9 11)
theorem t43320_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,9,5,8,6] [] [] t43320 = true := by
  decide +kernel
def t43319 : CertTree := (.conflictDup 4 6 8 10)
theorem t43319_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,0,5,8,6] [] [] t43319 = true := by
  decide +kernel
def t43318 : CertTree := (.conflictDup 3 5 8 10)
theorem t43318_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,0,5,8,6] [] [] t43318 = true := by
  decide +kernel
def t43317 : CertTree := (.dual 9999 [(571,p 0x2e520e44831468a41852082902),(286,p 0x2a4a0e3c731468a41852082902),(1143,p 0x26420e3c73142908)] [])
theorem t43317_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,0,5,8,6] [] [] t43317 = true := by
  decide +kernel
def t43316 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43316_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,0,5,8,6] [9] [] t43316 = true := by
  decide +kernel
def t43315 : CertTree := (.conflictDup 7 9 9 11)
theorem t43315_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,9,5,8,6] [] [] t43315 = true := by
  decide +kernel
def t43314 : CertTree := (.dual 9999 [(476,p 0x2e5a0e290614828f34618830c2),(476,p 0x990838d1c318818c2),(477,p 0x12840d1c318818c2),(476,p 0x12840b1c318818c2)] [])
theorem t43314_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,9,0,5,8,6] [] [] t43314 = true := by
  decide +kernel
def t43313 : CertTree := (.conflictDup 3 5 8 10)
theorem t43313_ok : checkTreeNode 12 85 10 [1,2,0,9,4,7,0,0,5,8,6] [] [] t43313 = true := by
  decide +kernel
def t43312 : CertTree := (.conflictDup 1 3 4 6)
theorem t43312_ok : checkTreeNode 12 85 10 [1,2,9,0,4,7,0,0,5,8,6] [] [] t43312 = true := by
  decide +kernel
def t43311 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43311_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,0,5,8,6] [9] [] t43311 = true := by
  decide +kernel
def t43310 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43310_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,5,6,7] [] [] t43310 = true := by
  decide +kernel
def t43309 : CertTree := (.conflictDup 4 6 9 11)
theorem t43309_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,5,6,7] [] [] t43309 = true := by
  decide +kernel
def t43308 : CertTree := (.conflictDup 3 5 9 11)
theorem t43308_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,5,6,7] [] [] t43308 = true := by
  decide +kernel
def t43307 : CertTree := (.conflictDup 1 3 8 10)
theorem t43307_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,5,6,7] [] [] t43307 = true := by
  decide +kernel
def t43306 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43306_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,5,6,7] [9] [] t43306 = true := by
  decide +kernel
def t21806 : CertTree := (.conflictDup 7 9 9 11)
theorem t21806_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,5,7,6] [] [] t21806 = true := by
  decide +kernel
def t21805 : CertTree := (.branch false t43321 [(2,t43322),(3,t43323),(5,t43324),(7,t43325)])
theorem t21805_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,5,7,6] [] [] t21805 = true := by
  dsimp only [t21805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43321_ok,t43322_ok,t43323_ok,t43324_ok,t43325_ok]
  decide +kernel
def t21804 : CertTree := (.conflictDup 4 6 8 10)
theorem t21804_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,5,7,6] [] [] t21804 = true := by
  decide +kernel
def t21803 : CertTree := (.conflictDup 3 5 8 10)
theorem t21803_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,5,7,6] [] [] t21803 = true := by
  decide +kernel
def t21802 : CertTree := (.dual 4 [(1,p 0x4d13463142908),(1,p 0x44f3463142908),(1,p 0x39ce)] [])
theorem t21802_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,5,7,6] [] [] t21802 = true := by
  decide +kernel
def t21801 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21801_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,5,7,6] [8] [] t21801 = true := by
  decide +kernel
def t21800 : CertTree := (.branch false t43316 [(2,t43317),(3,t43318),(5,t43319),(7,t43320)])
theorem t21800_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,5,8,6] [] [] t21800 = true := by
  dsimp only [t21800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43316_ok,t43317_ok,t43318_ok,t43319_ok,t43320_ok]
  decide +kernel
def t21799 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c890628f2c518828c2),(834,p 0x5cb52478e628b1c318818c2)] [])
theorem t21799_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,8,5,0,6] [] [] t21799 = true := by
  decide +kernel
def t21798 : CertTree := (.dual 10003 [(227,p 0x172d492e5a0e290612828f34618830c2),(228,p 0x172d492e520e250612828f34618830c2),(227,p 0x172d492e520e250612828f34618828c2),(682,p 0x5cb524990838b1c318818c2)] [])
theorem t21798_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,7,0,5,0,6] [] [] t21798 = true := by
  decide +kernel
def t21797 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t21797_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,7,0,5,0,6] [] [] t21797 = true := by
  decide +kernel
def t21796 : CertTree := (.dual 10001 [(360,p 0x172d492e520e4c831468a41852082902),(271,p 0x172d492a4a0e3c731468a41852082902),(360,p 0x172d492a4a0e3c731458a41842082102),(1081,p 0x172d4926420e3c73142908)] [])
theorem t21796_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,7,0,5,0,6] [] [] t21796 = true := by
  decide +kernel
def t21795 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21795_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,5,0,6] [8] [] t21795 = true := by
  decide +kernel
def t21794 : CertTree := (.branch false t43311 [(2,t43312),(3,t43313),(6,t43314),(7,t43315)])
theorem t21794_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,0,5,8,6] [] [] t21794 = true := by
  dsimp only [t21794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43311_ok,t43312_ok,t43313_ok,t43314_ok,t43315_ok]
  decide +kernel
def t21793 : CertTree := (.dual 10003 [(667,p 0x172d4916a41728e612728f34618830c2),(333,p 0xb96a48a52088e730b1c318818c2),(333,p 0x1729490e738b1c318818c2)] [])
theorem t21793_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,8,5,0,6] [] [] t21793 = true := by
  decide +kernel
def t21792 : CertTree := (.dual 10003 [(227,p 0x172d492e5a0e290612828f34618830c2),(228,p 0x172d492e520e250612828f34618830c2),(227,p 0x172d492e520e250612828f34618828c2),(682,p 0x5cb524990838b1c318818c2)] [])
theorem t21792_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,8,0,5,0,6] [] [] t21792 = true := by
  decide +kernel
def t21791 : CertTree := (.dual 21 [(1,p 0x172d492eb94730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t21791_ok : checkTreeNode 12 85 9 [1,2,0,8,4,7,0,0,5,0,6] [] [] t21791 = true := by
  decide +kernel
def t21790 : CertTree := (.conflictDup 0 3 4 6)
theorem t21790_ok : checkTreeNode 12 85 9 [1,2,8,0,4,7,0,0,5,0,6] [] [] t21790 = true := by
  decide +kernel
def t21789 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t21789_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,0,5,0,6] [8] [] t21789 = true := by
  decide +kernel
def t21788 : CertTree := (.conflictDup 7 9 9 11)
theorem t21788_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,5,6,7] [] [] t21788 = true := by
  decide +kernel
def t21787 : CertTree := (.branch false t43306 [(2,t43307),(3,t43308),(5,t43309),(7,t43310)])
theorem t21787_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,5,6,7] [] [] t21787 = true := by
  dsimp only [t21787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43306_ok,t43307_ok,t43308_ok,t43309_ok,t43310_ok]
  decide +kernel
def t21786 : CertTree := (.dual 10003 [(667,p 0x5d728e612728f34618830c2),(666,p 0x2678e730b1c318818c2)] [])
theorem t21786_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,5,6,7] [] [] t21786 = true := by
  decide +kernel
def t21785 : CertTree := (.dual 10003 [(577,p 0x5d74c8314398834518828c2),(449,p 0x5d33c731439882c518828c2),(192,p 0x4cf34631418c6),(577,p 0x2279a318a),(192,p 0x39ce)] [])
theorem t21785_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,5,6,7] [] [] t21785 = true := by
  decide +kernel
def t21784 : CertTree := (.conflictDup 0 3 8 10)
theorem t21784_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,5,6,7] [] [] t21784 = true := by
  decide +kernel
def t21783 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21783_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,5,6,7] [8] [] t21783 = true := by
  decide +kernel
def t10538 : CertTree := (.branch false t21801 [(2,t21802),(3,t21803),(5,t21804),(6,t21805),(7,t21806)])
theorem t10538_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,5,7,6] [] [] t10538 = true := by
  dsimp only [t10538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21801_ok,t21802_ok,t21803_ok,t21804_ok,t21805_ok,t21806_ok]
  decide +kernel
def t10537 : CertTree := (.dual 9 [(1,p 0x2e5a922d482a990628d2c518828c2),(1,p 0xa528318c)] [])
theorem t10537_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,5,0,6] [] [] t10537 = true := by
  decide +kernel
def t10536 : CertTree := (.branch false t21795 [(2,t21796),(3,t21797),(5,t21798),(7,t21799),(9,t21800)])
theorem t10536_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,5,0,6] [] [] t10536 = true := by
  dsimp only [t10536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21795_ok,t21796_ok,t21797_ok,t21798_ok,t21799_ok,t21800_ok]
  decide +kernel
def t10535 : CertTree := (.branch false t21789 [(2,t21790),(3,t21791),(6,t21792),(7,t21793),(9,t21794)])
theorem t10535_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,5,0,6] [] [] t10535 = true := by
  dsimp only [t10535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21789_ok,t21790_ok,t21791_ok,t21792_ok,t21793_ok,t21794_ok]
  decide +kernel
def t10534 : CertTree := (.dual 9995 [(312,p 0x2e5a925d74c8314398834618830c2),(313,p 0x2e5a925d74c8314398834518828c2),(312,p 0x2e5a925d54c8314398834518828c2)] [])
theorem t10534_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,5,0,6] [] [] t10534 = true := by
  decide +kernel
def t10533 : CertTree := (.dual 10000 [(698,p 0x2e5a925d344831468a41852082902),(232,p 0x172d492a99e398a2c520c2904),(930,p 0x2e5a924d13c73142908),(233,p 0x2e5a924cf3463142908)] [])
theorem t10533_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,5,0,6] [] [] t10533 = true := by
  decide +kernel
def t10532 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10532_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,5,0,6] [7] [] t10532 = true := by
  decide +kernel
def t10531 : CertTree := (.branch false t21783 [(2,t21784),(3,t21785),(5,t21786),(6,t21787),(7,t21788)])
theorem t10531_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,5,6,7] [] [] t10531 = true := by
  dsimp only [t10531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21783_ok,t21784_ok,t21785_ok,t21786_ok,t21787_ok,t21788_ok]
  decide +kernel
def t10530 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10530_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,5,6,0] [] [] t10530 = true := by
  decide +kernel
def t10529 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10529_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,5,6,0] [] [] t10529 = true := by
  decide +kernel
def t10528 : CertTree := (.conflictDup 4 6 8 10)
theorem t10528_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,5,6,0] [] [] t10528 = true := by
  decide +kernel
def t10527 : CertTree := (.conflictDup 3 5 8 10)
theorem t10527_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,5,6,0] [] [] t10527 = true := by
  decide +kernel
def t10526 : CertTree := (.dual 10000 [(64,p 0x5cb5a85ad25d344731468c41852082902),(1019,p 0x5cb5a85ad25d344731468a41842082102),(63,p 0x5cb5a85ad24d344731468a41842082102),(128,p 0x5cb5a85ad24d144731458841842082102),(382,p 0x5cb5a85ad24513c63142908),(382,p 0x2e5ad444f3463142108),(64,p 0x2d6b2279a318a),(382,p 0xb5ac89e318c),(2739,p 0x5ad6)] [])
theorem t10526_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,5,6,0] [] [] t10526 = true := by
  decide +kernel
def t10525 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t10525_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,5,6,0] [7] [] t10525 = true := by
  decide +kernel
def t4307 : CertTree := (.branch false t10532 [(2,t10533),(3,t10534),(5,t10535),(6,t10536),(7,t10537),(9,t10538)])
theorem t4307_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,5,0,6] [] [] t4307 = true := by
  dsimp only [t4307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10532_ok,t10533_ok,t10534_ok,t10535_ok,t10536_ok,t10537_ok,t10538_ok]
  decide +kernel
def t4306 : CertTree := (.branch false t10525 [(2,t10526),(3,t10527),(5,t10528),(6,t10529),(7,t10530),(10,t10531)])
theorem t4306_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,5,6,0] [] [] t4306 = true := by
  dsimp only [t4306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10525_ok,t10526_ok,t10527_ok,t10528_ok,t10529_ok,t10530_ok,t10531_ok]
  decide +kernel
def t4305 : CertTree := (.dual 10000 [(833,p 0xbae5a922d482a890628d2c518828c2),(417,p 0xbae5a922d482a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4305_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,6,5,0,0] [] [] t4305 = true := by
  decide +kernel
def t4304 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4304_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,6,0,5,0,0] [] [] t4304 = true := by
  decide +kernel
def t4303 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4303_ok : checkTreeNode 12 85 7 [1,2,0,0,4,6,0,0,5,0,0] [] [] t4303 = true := by
  decide +kernel
def t4302 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4302_ok : checkTreeNode 12 85 7 [1,2,0,6,4,0,0,0,5,0,0] [] [] t4302 = true := by
  decide +kernel
def t4301 : CertTree := (.dual 9999 [(588,p 0xbae5a925d74c831478c41852082902),(294,p 0xbae5a925d544831468c41852082902),(147,p 0x2eb96a49144f1cc5162906),(368,p 0x5d72d492279a318a),(221,p 0x172d4a2279a318a),(735,p 0x2e5294),(2647,p 0x5ad6)] [])
theorem t4301_ok : checkTreeNode 12 85 7 [1,2,6,0,4,0,0,0,5,0,0] [] [] t4301 = true := by
  decide +kernel
def t4300 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t4300_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,5,0,0] [6] [] t4300 = true := by
  decide +kernel
def t1517 : CertTree := (.branch false t4300 [(2,t4301),(3,t4302),(5,t4303),(6,t4304),(7,t4305),(9,t4306),(10,t4307)])
theorem t1517_ok : checkTreeNode 12 85 6 [1,2,0,0,4,0,0,0,5,0,0] [] [] t1517 = true := by
  dsimp only [t1517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4300_ok,t4301_ok,t4302_ok,t4303_ok,t4304_ok,t4305_ok,t4306_ok,t4307_ok]
  decide +kernel
end Pure12L85
