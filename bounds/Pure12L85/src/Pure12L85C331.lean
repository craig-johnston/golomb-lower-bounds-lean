import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205696 : CertTree := (.conflictDup 4 6 6 9)
theorem t205696_ok : checkTreeNode 12 85 15 [1,5,4,0,8,14,3,12,7,11,2] [] [] t205696 = true := by
  decide +kernel
def t205695 : CertTree := (.conflictDup 2 4 8 10)
theorem t205695_ok : checkTreeNode 12 85 15 [1,5,4,14,8,0,3,12,7,11,2] [] [] t205695 = true := by
  decide +kernel
def t205694 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205694_ok : checkTreeNode 12 85 15 [1,5,4,0,8,0,3,12,7,11,2] [14] [] t205694 = true := by
  decide +kernel
def t205693 : CertTree := (.conflictDup 4 6 8 11)
theorem t205693_ok : checkTreeNode 12 85 15 [1,5,4,0,7,14,3,12,8,11,2] [] [] t205693 = true := by
  decide +kernel
def t205692 : CertTree := (.conflictDup 3 5 8 11)
theorem t205692_ok : checkTreeNode 12 85 15 [1,5,4,14,7,0,3,12,8,11,2] [] [] t205692 = true := by
  decide +kernel
def t205691 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205691_ok : checkTreeNode 12 85 15 [1,5,4,0,7,0,3,12,8,11,2] [14] [] t205691 = true := by
  decide +kernel
def t205586 : CertTree := (.conflictDup 0 4 7 11)
theorem t205586_ok : checkTreeNode 12 85 15 [1,11,10,7,0,3,5,14,9,4,2] [] [] t205586 = true := by
  decide +kernel
def t205585 : CertTree := (.conflictDup 0 3 4 7)
theorem t205585_ok : checkTreeNode 12 85 15 [1,11,10,7,14,3,5,0,9,4,2] [] [] t205585 = true := by
  decide +kernel
def t205584 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205584_ok : checkTreeNode 12 85 15 [1,11,10,7,0,3,5,0,9,4,2] [14] [] t205584 = true := by
  decide +kernel
def t205583 : CertTree := (.conflictDup 1 4 7 11)
theorem t205583_ok : checkTreeNode 12 85 15 [1,10,12,7,0,3,5,14,9,4,2] [] [] t205583 = true := by
  decide +kernel
def t205582 : CertTree := (.conflictDup 1 3 4 7)
theorem t205582_ok : checkTreeNode 12 85 15 [1,10,12,7,14,3,5,0,9,4,2] [] [] t205582 = true := by
  decide +kernel
def t205581 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205581_ok : checkTreeNode 12 85 15 [1,10,12,7,0,3,5,0,9,4,2] [14] [] t205581 = true := by
  decide +kernel
def t205580 : CertTree := (.conflictDup 0 4 7 11)
theorem t205580_ok : checkTreeNode 12 85 15 [1,11,7,10,0,3,5,14,9,4,2] [] [] t205580 = true := by
  decide +kernel
def t205579 : CertTree := (.conflictDup 2 4 4 6)
theorem t205579_ok : checkTreeNode 12 85 15 [1,11,7,10,14,3,5,0,9,4,2] [] [] t205579 = true := by
  decide +kernel
def t205578 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205578_ok : checkTreeNode 12 85 15 [1,11,7,10,0,3,5,0,9,4,2] [14] [] t205578 = true := by
  decide +kernel
def t195659 : CertTree := (.branch false t205694 [(3,t205695),(5,t205696)])
theorem t195659_ok : checkTreeNode 12 85 14 [1,5,4,0,8,0,3,12,7,11,2] [] [] t195659 = true := by
  dsimp only [t195659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205694_ok,t205695_ok,t205696_ok]
  decide +kernel
def t195658 : CertTree := (.branch false t205691 [(3,t205692),(5,t205693)])
theorem t195658_ok : checkTreeNode 12 85 14 [1,5,4,0,7,0,3,12,8,11,2] [] [] t195658 = true := by
  dsimp only [t195658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205691_ok,t205692_ok,t205693_ok]
  decide +kernel
def t195657 : CertTree := (.conflictDup 6 8 9 11)
theorem t195657_ok : checkTreeNode 12 85 14 [1,5,4,0,7,11,3,12,8,13,2] [] [] t195657 = true := by
  decide +kernel
def t195656 : CertTree := (.conflictDup 3 5 7 9)
theorem t195656_ok : checkTreeNode 12 85 14 [1,5,4,13,7,11,3,12,8,0,2] [] [] t195656 = true := by
  decide +kernel
def t195655 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t195655_ok : checkTreeNode 12 85 14 [1,5,4,0,7,11,3,12,8,0,2] [13] [] t195655 = true := by
  decide +kernel
def t195404 : CertTree := (.branch false t205584 [(4,t205585),(7,t205586)])
theorem t195404_ok : checkTreeNode 12 85 14 [1,11,10,7,0,3,5,0,9,4,2] [] [] t195404 = true := by
  dsimp only [t195404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205584_ok,t205585_ok,t205586_ok]
  decide +kernel
def t195403 : CertTree := (.branch false t205581 [(4,t205582),(7,t205583)])
theorem t195403_ok : checkTreeNode 12 85 14 [1,10,12,7,0,3,5,0,9,4,2] [] [] t195403 = true := by
  dsimp only [t195403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205581_ok,t205582_ok,t205583_ok]
  decide +kernel
def t195402 : CertTree := (.conflictDup 1 4 7 10)
theorem t195402_ok : checkTreeNode 12 85 14 [1,11,9,7,0,3,5,10,13,4,2] [] [] t195402 = true := by
  decide +kernel
def t195401 : CertTree := (.conflictDup 0 3 4 7)
theorem t195401_ok : checkTreeNode 12 85 14 [1,11,9,7,13,3,5,10,0,4,2] [] [] t195401 = true := by
  decide +kernel
def t195400 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195400_ok : checkTreeNode 12 85 14 [1,11,9,7,0,3,5,10,0,4,2] [13] [] t195400 = true := by
  decide +kernel
def t195399 : CertTree := (.conflictDup 1 4 7 10)
theorem t195399_ok : checkTreeNode 12 85 14 [1,9,12,7,0,3,5,13,11,4,2] [] [] t195399 = true := by
  decide +kernel
def t195398 : CertTree := (.conflictDup 1 3 4 7)
theorem t195398_ok : checkTreeNode 12 85 14 [1,9,12,7,13,3,5,0,11,4,2] [] [] t195398 = true := by
  decide +kernel
def t195397 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195397_ok : checkTreeNode 12 85 14 [1,9,12,7,0,3,5,0,11,4,2] [13] [] t195397 = true := by
  decide +kernel
def t195396 : CertTree := (.conflictDup 4 7 8 11)
theorem t195396_ok : checkTreeNode 12 85 14 [1,9,0,7,11,3,5,12,13,4,2] [] [] t195396 = true := by
  decide +kernel
def t195395 : CertTree := (.conflictDup 2 4 5 8)
theorem t195395_ok : checkTreeNode 12 85 14 [1,9,13,7,11,3,5,12,0,4,2] [] [] t195395 = true := by
  decide +kernel
def t195394 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195394_ok : checkTreeNode 12 85 14 [1,9,0,7,11,3,5,12,0,4,2] [13] [] t195394 = true := by
  decide +kernel
def t195393 : CertTree := (.branch false t205578 [(4,t205579),(7,t205580)])
theorem t195393_ok : checkTreeNode 12 85 14 [1,11,7,10,0,3,5,0,9,4,2] [] [] t195393 = true := by
  dsimp only [t195393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205578_ok,t205579_ok,t205580_ok]
  decide +kernel
def t195392 : CertTree := (.conflictDup 1 3 8 10)
theorem t195392_ok : checkTreeNode 12 85 14 [1,10,7,9,12,3,5,0,13,4,2] [] [] t195392 = true := by
  decide +kernel
def t195391 : CertTree := (.conflictDup 0 3 6 8)
theorem t195391_ok : checkTreeNode 12 85 14 [1,10,7,9,12,3,5,13,0,4,2] [] [] t195391 = true := by
  decide +kernel
def t195390 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t195390_ok : checkTreeNode 12 85 14 [1,10,7,9,12,3,5,0,0,4,2] [13] [] t195390 = true := by
  decide +kernel
def t195389 : CertTree := (.conflictDup 0 3 8 10)
theorem t195389_ok : checkTreeNode 12 85 14 [1,9,7,11,12,3,5,0,13,4,2] [] [] t195389 = true := by
  decide +kernel
def t195388 : CertTree := (.conflictDup 2 4 6 8)
theorem t195388_ok : checkTreeNode 12 85 14 [1,9,7,11,12,3,5,13,0,4,2] [] [] t195388 = true := by
  decide +kernel
def t195387 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t195387_ok : checkTreeNode 12 85 14 [1,9,7,11,12,3,5,0,0,4,2] [13] [] t195387 = true := by
  decide +kernel
def t175031 : CertTree := (.advance 9 11 t195659)
theorem t175031_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,3,12,7,11,2] [] [] t175031 = true := by
  dsimp only [t175031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195659_ok]
  decide +kernel
def t175030 : CertTree := (.conflictDup 4 6 8 11)
theorem t175030_ok : checkTreeNode 12 85 13 [1,5,4,0,8,12,3,0,7,11,2] [] [] t175030 = true := by
  decide +kernel
def t175029 : CertTree := (.conflictDup 3 5 8 11)
theorem t175029_ok : checkTreeNode 12 85 13 [1,5,4,12,8,0,3,0,7,11,2] [] [] t175029 = true := by
  decide +kernel
def t175028 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175028_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,3,0,7,11,2] [12] [] t175028 = true := by
  decide +kernel
def t175027 : CertTree := (.conflictDup 6 8 9 11)
theorem t175027_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,3,11,7,12,2] [] [] t175027 = true := by
  decide +kernel
def t175026 : CertTree := (.dual 10 [(2,p 0x5cb52458841842082102),(1,p 0x5a94)] [])
theorem t175026_ok : checkTreeNode 12 85 13 [1,5,4,0,8,12,3,11,7,0,2] [] [] t175026 = true := by
  decide +kernel
def t175025 : CertTree := (.conflictDup 1 4 6 9)
theorem t175025_ok : checkTreeNode 12 85 13 [1,5,4,12,8,0,3,11,7,0,2] [] [] t175025 = true := by
  decide +kernel
def t175024 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t175024_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,3,11,7,0,2] [12] [] t175024 = true := by
  decide +kernel
def t175023 : CertTree := (.conflictDup 5 7 9 11)
theorem t175023_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,3,0,7,12,2] [] [] t175023 = true := by
  decide +kernel
def t175022 : CertTree := (.conflictDup 4 6 7 9)
theorem t175022_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,3,12,7,0,2] [] [] t175022 = true := by
  decide +kernel
def t175021 : CertTree := (.conflictDup 0 4 4 7)
theorem t175021_ok : checkTreeNode 12 85 13 [1,5,4,12,8,11,3,0,7,0,2] [] [] t175021 = true := by
  decide +kernel
def t175020 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t175020_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,3,0,7,0,2] [12] [] t175020 = true := by
  decide +kernel
def t175019 : CertTree := (.advance 9 11 t195658)
theorem t175019_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,3,12,8,11,2] [] [] t175019 = true := by
  dsimp only [t175019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195658_ok]
  decide +kernel
def t175018 : CertTree := (.conflictDup 4 6 8 10)
theorem t175018_ok : checkTreeNode 12 85 13 [1,5,4,0,7,12,3,0,8,11,2] [] [] t175018 = true := by
  decide +kernel
def t175017 : CertTree := (.conflictDup 1 4 8 11)
theorem t175017_ok : checkTreeNode 12 85 13 [1,5,4,12,7,0,3,0,8,11,2] [] [] t175017 = true := by
  decide +kernel
def t175016 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175016_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,3,0,8,11,2] [12] [] t175016 = true := by
  decide +kernel
def t175015 : CertTree := (.conflictDup 6 8 9 11)
theorem t175015_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,3,11,8,12,2] [] [] t175015 = true := by
  decide +kernel
def t175014 : CertTree := (.conflictDup 4 6 7 9)
theorem t175014_ok : checkTreeNode 12 85 13 [1,5,4,0,7,12,3,11,8,0,2] [] [] t175014 = true := by
  decide +kernel
def t175013 : CertTree := (.conflictDup 3 5 7 9)
theorem t175013_ok : checkTreeNode 12 85 13 [1,5,4,12,7,0,3,11,8,0,2] [] [] t175013 = true := by
  decide +kernel
def t175012 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t175012_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,3,11,8,0,2] [12] [] t175012 = true := by
  decide +kernel
def t175011 : CertTree := (.conflictDup 5 7 9 11)
theorem t175011_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,3,0,8,12,2] [] [] t175011 = true := by
  decide +kernel
def t175010 : CertTree := (.branch false t195655 [(3,t195656),(9,t195657)])
theorem t175010_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,3,12,8,0,2] [] [] t175010 = true := by
  dsimp only [t175010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195655_ok,t195656_ok,t195657_ok]
  decide +kernel
def t175009 : CertTree := (.conflictDup 1 4 4 7)
theorem t175009_ok : checkTreeNode 12 85 13 [1,5,4,12,7,11,3,0,8,0,2] [] [] t175009 = true := by
  decide +kernel
def t175008 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t175008_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,3,0,8,0,2] [12] [] t175008 = true := by
  decide +kernel
def t174682 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174682_ok : checkTreeNode 12 85 13 [1,0,8,7,0,3,10,12,5,4,2] [] [] t174682 = true := by
  decide +kernel
def t174681 : CertTree := (.conflictDup 2 4 4 6)
theorem t174681_ok : checkTreeNode 12 85 13 [1,0,8,7,12,3,10,0,5,4,2] [] [] t174681 = true := by
  decide +kernel
def t174680 : CertTree := (.conflictDup 0 2 5 7)
theorem t174680_ok : checkTreeNode 12 85 13 [1,12,8,7,0,3,10,0,5,4,2] [] [] t174680 = true := by
  decide +kernel
def t174679 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174679_ok : checkTreeNode 12 85 13 [1,0,8,7,0,3,10,0,5,4,2] [12] [] t174679 = true := by
  decide +kernel
def t174678 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174678_ok : checkTreeNode 12 85 13 [1,0,7,8,0,3,10,12,5,4,2] [] [] t174678 = true := by
  decide +kernel
def t174677 : CertTree := (.conflictDup 2 4 4 6)
theorem t174677_ok : checkTreeNode 12 85 13 [1,0,7,8,12,3,10,0,5,4,2] [] [] t174677 = true := by
  decide +kernel
def t174676 : CertTree := (.conflictDup 0 2 5 7)
theorem t174676_ok : checkTreeNode 12 85 13 [1,12,7,8,0,3,10,0,5,4,2] [] [] t174676 = true := by
  decide +kernel
def t174675 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174675_ok : checkTreeNode 12 85 13 [1,0,7,8,0,3,10,0,5,4,2] [12] [] t174675 = true := by
  decide +kernel
def t174606 : CertTree := (.advance 8 10 t195404)
theorem t174606_ok : checkTreeNode 12 85 13 [1,11,10,7,0,3,5,0,9,4,2] [] [] t174606 = true := by
  dsimp only [t174606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195404_ok]
  decide +kernel
def t174605 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174605_ok : checkTreeNode 12 85 13 [1,10,0,7,0,3,5,12,9,4,2] [] [] t174605 = true := by
  decide +kernel
def t174604 : CertTree := (.conflictDup 4 6 8 11)
theorem t174604_ok : checkTreeNode 12 85 13 [1,10,0,7,12,3,5,0,9,4,2] [] [] t174604 = true := by
  decide +kernel
def t174603 : CertTree := (.advance 8 10 t195403)
theorem t174603_ok : checkTreeNode 12 85 13 [1,10,12,7,0,3,5,0,9,4,2] [] [] t174603 = true := by
  dsimp only [t174603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195403_ok]
  decide +kernel
def t174602 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174602_ok : checkTreeNode 12 85 13 [1,10,0,7,0,3,5,0,9,4,2] [12] [] t174602 = true := by
  decide +kernel
def t174601 : CertTree := (.branch false t195400 [(4,t195401),(8,t195402)])
theorem t174601_ok : checkTreeNode 12 85 13 [1,11,9,7,0,3,5,10,0,4,2] [] [] t174601 = true := by
  dsimp only [t174601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195400_ok,t195401_ok,t195402_ok]
  decide +kernel
def t174600 : CertTree := (.conflictDup 2 4 8 10)
theorem t174600_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,0,12,4,2] [] [] t174600 = true := by
  decide +kernel
def t174599 : CertTree := (.conflictDup 0 3 5 8)
theorem t174599_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,12,0,4,2] [] [] t174599 = true := by
  decide +kernel
def t174598 : CertTree := (.conflictDup 0 3 4 7)
theorem t174598_ok : checkTreeNode 12 85 13 [1,10,9,7,12,3,5,0,0,4,2] [] [] t174598 = true := by
  decide +kernel
def t174597 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174597_ok : checkTreeNode 12 85 13 [1,10,9,7,0,3,5,0,0,4,2] [12] [] t174597 = true := by
  decide +kernel
def t174596 : CertTree := (.conflictDup 6 8 8 11)
theorem t174596_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,12,11,4,2] [] [] t174596 = true := by
  decide +kernel
def t174595 : CertTree := (.conflictDup 4 6 8 10)
theorem t174595_ok : checkTreeNode 12 85 13 [1,9,0,7,12,3,5,0,11,4,2] [] [] t174595 = true := by
  decide +kernel
def t174594 : CertTree := (.branch false t195397 [(4,t195398),(7,t195399)])
theorem t174594_ok : checkTreeNode 12 85 13 [1,9,12,7,0,3,5,0,11,4,2] [] [] t174594 = true := by
  dsimp only [t174594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195397_ok,t195398_ok,t195399_ok]
  decide +kernel
def t174593 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174593_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,0,11,4,2] [12] [] t174593 = true := by
  decide +kernel
def t174592 : CertTree := (.conflictDup 6 8 8 10)
theorem t174592_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,11,12,4,2] [] [] t174592 = true := by
  decide +kernel
def t174591 : CertTree := (.conflictDup 3 5 5 8)
theorem t174591_ok : checkTreeNode 12 85 13 [1,9,0,7,12,3,5,11,0,4,2] [] [] t174591 = true := by
  decide +kernel
def t174590 : CertTree := (.conflictDup 2 4 5 8)
theorem t174590_ok : checkTreeNode 12 85 13 [1,9,12,7,0,3,5,11,0,4,2] [] [] t174590 = true := by
  decide +kernel
def t174589 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174589_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,5,11,0,4,2] [12] [] t174589 = true := by
  decide +kernel
def t174588 : CertTree := (.conflictDup 3 5 8 11)
theorem t174588_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,0,12,4,2] [] [] t174588 = true := by
  decide +kernel
def t174587 : CertTree := (.branch false t195394 [(2,t195395),(8,t195396)])
theorem t174587_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,12,0,4,2] [] [] t174587 = true := by
  dsimp only [t174587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195394_ok,t195395_ok,t195396_ok]
  decide +kernel
def t174586 : CertTree := (.conflictDup 2 4 4 7)
theorem t174586_ok : checkTreeNode 12 85 13 [1,9,12,7,11,3,5,0,0,4,2] [] [] t174586 = true := by
  decide +kernel
def t174585 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174585_ok : checkTreeNode 12 85 13 [1,9,0,7,11,3,5,0,0,4,2] [12] [] t174585 = true := by
  decide +kernel
def t174584 : CertTree := (.conflictDup 2 4 8 11)
theorem t174584_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,0,12,4,2] [] [] t174584 = true := by
  decide +kernel
def t174583 : CertTree := (.conflictDup 1 3 5 8)
theorem t174583_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,12,0,4,2] [] [] t174583 = true := by
  decide +kernel
def t174582 : CertTree := (.conflictDup 1 3 4 7)
theorem t174582_ok : checkTreeNode 12 85 13 [1,9,11,7,12,3,5,0,0,4,2] [] [] t174582 = true := by
  decide +kernel
def t174581 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174581_ok : checkTreeNode 12 85 13 [1,9,11,7,0,3,5,0,0,4,2] [12] [] t174581 = true := by
  decide +kernel
def t174580 : CertTree := (.conflictDup 3 5 7 9)
theorem t174580_ok : checkTreeNode 12 85 13 [1,0,7,10,11,3,5,12,9,4,2] [] [] t174580 = true := by
  decide +kernel
def t174579 : CertTree := (.conflictDup 0 2 8 10)
theorem t174579_ok : checkTreeNode 12 85 13 [1,12,7,10,11,3,5,0,9,4,2] [] [] t174579 = true := by
  decide +kernel
def t174578 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t174578_ok : checkTreeNode 12 85 13 [1,0,7,10,11,3,5,0,9,4,2] [12] [] t174578 = true := by
  decide +kernel
def t174577 : CertTree := (.advance 8 10 t195393)
theorem t174577_ok : checkTreeNode 12 85 13 [1,11,7,10,0,3,5,0,9,4,2] [] [] t174577 = true := by
  dsimp only [t174577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195393_ok]
  decide +kernel
def t174576 : CertTree := (.conflictDup 0 3 8 11)
theorem t174576_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,0,12,4,2] [] [] t174576 = true := by
  decide +kernel
def t174575 : CertTree := (.conflictDup 1 3 6 8)
theorem t174575_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,12,0,4,2] [] [] t174575 = true := by
  decide +kernel
def t174574 : CertTree := (.branch false t195390 [(7,t195391),(8,t195392)])
theorem t174574_ok : checkTreeNode 12 85 13 [1,10,7,9,12,3,5,0,0,4,2] [] [] t174574 = true := by
  dsimp only [t174574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195390_ok,t195391_ok,t195392_ok]
  decide +kernel
def t174573 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174573_ok : checkTreeNode 12 85 13 [1,10,7,9,0,3,5,0,0,4,2] [12] [] t174573 = true := by
  decide +kernel
def t174572 : CertTree := (.conflictDup 2 4 8 11)
theorem t174572_ok : checkTreeNode 12 85 13 [1,9,7,11,0,3,5,0,12,4,2] [] [] t174572 = true := by
  decide +kernel
def t174571 : CertTree := (.conflictDup 0 3 6 8)
theorem t174571_ok : checkTreeNode 12 85 13 [1,9,7,11,0,3,5,12,0,4,2] [] [] t174571 = true := by
  decide +kernel
def t174570 : CertTree := (.branch false t195387 [(7,t195388),(8,t195389)])
theorem t174570_ok : checkTreeNode 12 85 13 [1,9,7,11,12,3,5,0,0,4,2] [] [] t174570 = true := by
  dsimp only [t174570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195387_ok,t195388_ok,t195389_ok]
  decide +kernel
def t174569 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174569_ok : checkTreeNode 12 85 13 [1,9,7,11,0,3,5,0,0,4,2] [12] [] t174569 = true := by
  decide +kernel
def t141308 : CertTree := (.branch false t175028 [(3,t175029),(5,t175030),(7,t175031)])
theorem t141308_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,3,0,7,11,2] [] [] t141308 = true := by
  dsimp only [t141308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175028_ok,t175029_ok,t175030_ok,t175031_ok]
  decide +kernel
def t141307 : CertTree := (.branch false t175024 [(3,t175025),(5,t175026),(9,t175027)])
theorem t141307_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,3,11,7,0,2] [] [] t141307 = true := by
  dsimp only [t141307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175024_ok,t175025_ok,t175026_ok,t175027_ok]
  decide +kernel
def t141306 : CertTree := (.branch false t175020 [(3,t175021),(7,t175022),(9,t175023)])
theorem t141306_ok : checkTreeNode 12 85 12 [1,5,4,0,8,11,3,0,7,0,2] [] [] t141306 = true := by
  dsimp only [t141306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175020_ok,t175021_ok,t175022_ok,t175023_ok]
  decide +kernel
def t141305 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t141305_ok : checkTreeNode 12 85 12 [1,5,4,11,8,0,3,0,7,0,2] [] [] t141305 = true := by
  decide +kernel
def t141304 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t141304_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,3,0,7,0,2] [11] [] t141304 = true := by
  decide +kernel
def t141303 : CertTree := (.branch false t175016 [(3,t175017),(5,t175018),(7,t175019)])
theorem t141303_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,3,0,8,11,2] [] [] t141303 = true := by
  dsimp only [t141303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175016_ok,t175017_ok,t175018_ok,t175019_ok]
  decide +kernel
def t141302 : CertTree := (.branch false t175012 [(3,t175013),(5,t175014),(9,t175015)])
theorem t141302_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,3,11,8,0,2] [] [] t141302 = true := by
  dsimp only [t141302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175012_ok,t175013_ok,t175014_ok,t175015_ok]
  decide +kernel
def t141301 : CertTree := (.branch false t175008 [(3,t175009),(7,t175010),(9,t175011)])
theorem t141301_ok : checkTreeNode 12 85 12 [1,5,4,0,7,11,3,0,8,0,2] [] [] t141301 = true := by
  dsimp only [t141301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175008_ok,t175009_ok,t175010_ok,t175011_ok]
  decide +kernel
def t141300 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t141300_ok : checkTreeNode 12 85 12 [1,5,4,11,7,0,3,0,8,0,2] [] [] t141300 = true := by
  decide +kernel
def t141299 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t141299_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,3,0,8,0,2] [11] [] t141299 = true := by
  decide +kernel
def t140932 : CertTree := (.branch false t174679 [(1,t174680),(4,t174681),(7,t174682)])
theorem t140932_ok : checkTreeNode 12 85 12 [1,0,8,7,0,3,10,0,5,4,2] [] [] t140932 = true := by
  dsimp only [t140932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174679_ok,t174680_ok,t174681_ok,t174682_ok]
  decide +kernel
def t140931 : CertTree := (.branch false t174675 [(1,t174676),(4,t174677),(7,t174678)])
theorem t140931_ok : checkTreeNode 12 85 12 [1,0,7,8,0,3,10,0,5,4,2] [] [] t140931 = true := by
  dsimp only [t140931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174675_ok,t174676_ok,t174677_ok,t174678_ok]
  decide +kernel
def t140849 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140849_ok : checkTreeNode 12 85 12 [1,0,10,7,0,3,5,11,9,4,2] [] [] t140849 = true := by
  decide +kernel
def t140848 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t140848_ok : checkTreeNode 12 85 12 [1,0,10,7,11,3,5,0,9,4,2] [] [] t140848 = true := by
  decide +kernel
def t140847 : CertTree := (.advance 0 2 t174606)
theorem t140847_ok : checkTreeNode 12 85 12 [1,11,10,7,0,3,5,0,9,4,2] [] [] t140847 = true := by
  dsimp only [t140847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174606_ok]
  decide +kernel
def t140846 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140846_ok : checkTreeNode 12 85 12 [1,0,10,7,0,3,5,0,9,4,2] [11] [] t140846 = true := by
  decide +kernel
def t140845 : CertTree := (.branch false t174602 [(2,t174603),(4,t174604),(7,t174605)])
theorem t140845_ok : checkTreeNode 12 85 12 [1,10,0,7,0,3,5,0,9,4,2] [] [] t140845 = true := by
  dsimp only [t140845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174602_ok,t174603_ok,t174604_ok,t174605_ok]
  decide +kernel
def t140844 : CertTree := (.conflictDup 6 8 8 10)
theorem t140844_ok : checkTreeNode 12 85 12 [1,0,9,7,0,3,5,10,11,4,2] [] [] t140844 = true := by
  decide +kernel
def t140843 : CertTree := (.conflictDup 3 5 5 8)
theorem t140843_ok : checkTreeNode 12 85 12 [1,0,9,7,11,3,5,10,0,4,2] [] [] t140843 = true := by
  decide +kernel
def t140842 : CertTree := (.advance 0 2 t174601)
theorem t140842_ok : checkTreeNode 12 85 12 [1,11,9,7,0,3,5,10,0,4,2] [] [] t140842 = true := by
  dsimp only [t140842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174601_ok]
  decide +kernel
def t140841 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140841_ok : checkTreeNode 12 85 12 [1,0,9,7,0,3,5,10,0,4,2] [11] [] t140841 = true := by
  decide +kernel
def t140840 : CertTree := (.branch false t174597 [(4,t174598),(7,t174599),(8,t174600)])
theorem t140840_ok : checkTreeNode 12 85 12 [1,10,9,7,0,3,5,0,0,4,2] [] [] t140840 = true := by
  dsimp only [t140840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174597_ok,t174598_ok,t174599_ok,t174600_ok]
  decide +kernel
def t140839 : CertTree := (.branch false t174593 [(2,t174594),(4,t174595),(7,t174596)])
theorem t140839_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,0,11,4,2] [] [] t140839 = true := by
  dsimp only [t140839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174593_ok,t174594_ok,t174595_ok,t174596_ok]
  decide +kernel
def t140838 : CertTree := (.branch false t174589 [(2,t174590),(4,t174591),(8,t174592)])
theorem t140838_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,11,0,4,2] [] [] t140838 = true := by
  dsimp only [t140838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174589_ok,t174590_ok,t174591_ok,t174592_ok]
  decide +kernel
def t140837 : CertTree := (.branch false t174585 [(2,t174586),(7,t174587),(8,t174588)])
theorem t140837_ok : checkTreeNode 12 85 12 [1,9,0,7,11,3,5,0,0,4,2] [] [] t140837 = true := by
  dsimp only [t140837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174585_ok,t174586_ok,t174587_ok,t174588_ok]
  decide +kernel
def t140836 : CertTree := (.branch false t174581 [(4,t174582),(7,t174583),(8,t174584)])
theorem t140836_ok : checkTreeNode 12 85 12 [1,9,11,7,0,3,5,0,0,4,2] [] [] t140836 = true := by
  dsimp only [t140836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174581_ok,t174582_ok,t174583_ok,t174584_ok]
  decide +kernel
def t140835 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140835_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,5,0,0,4,2] [11] [] t140835 = true := by
  decide +kernel
def t140834 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140834_ok : checkTreeNode 12 85 12 [1,0,7,10,0,3,5,11,9,4,2] [] [] t140834 = true := by
  decide +kernel
def t140833 : CertTree := (.branch false t174578 [(1,t174579),(7,t174580)])
theorem t140833_ok : checkTreeNode 12 85 12 [1,0,7,10,11,3,5,0,9,4,2] [] [] t140833 = true := by
  dsimp only [t140833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174578_ok,t174579_ok,t174580_ok]
  decide +kernel
def t140832 : CertTree := (.advance 0 2 t174577)
theorem t140832_ok : checkTreeNode 12 85 12 [1,11,7,10,0,3,5,0,9,4,2] [] [] t140832 = true := by
  dsimp only [t140832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174577_ok]
  decide +kernel
def t140831 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140831_ok : checkTreeNode 12 85 12 [1,0,7,10,0,3,5,0,9,4,2] [11] [] t140831 = true := by
  decide +kernel
def t140830 : CertTree := (.conflictDup 5 8 8 11)
theorem t140830_ok : checkTreeNode 12 85 12 [1,0,7,0,10,3,5,9,11,4,2] [] [] t140830 = true := by
  decide +kernel
def t140829 : CertTree := (.conflictDup 2 4 4 7)
theorem t140829_ok : checkTreeNode 12 85 12 [1,0,7,11,10,3,5,9,0,4,2] [] [] t140829 = true := by
  decide +kernel
def t140828 : CertTree := (.conflictDup 1 3 4 7)
theorem t140828_ok : checkTreeNode 12 85 12 [1,11,7,0,10,3,5,9,0,4,2] [] [] t140828 = true := by
  decide +kernel
def t140827 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t140827_ok : checkTreeNode 12 85 12 [1,0,7,0,10,3,5,9,0,4,2] [11] [] t140827 = true := by
  decide +kernel
def t140826 : CertTree := (.conflictDup 6 8 8 11)
theorem t140826_ok : checkTreeNode 12 85 12 [1,0,7,0,9,3,5,11,10,4,2] [] [] t140826 = true := by
  decide +kernel
def t140825 : CertTree := (.dual 10006 [(455,p 0xb96838b418520a21041a3082),(1363,p 0x1121070e1882)] [])
theorem t140825_ok : checkTreeNode 12 85 12 [1,0,7,11,9,3,5,0,10,4,2] [] [] t140825 = true := by
  decide +kernel
def t140824 : CertTree := (.conflictDup 0 2 4 6)
theorem t140824_ok : checkTreeNode 12 85 12 [1,11,7,0,9,3,5,0,10,4,2] [] [] t140824 = true := by
  decide +kernel
def t140823 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t140823_ok : checkTreeNode 12 85 12 [1,0,7,0,9,3,5,0,10,4,2] [11] [] t140823 = true := by
  decide +kernel
def t140822 : CertTree := (.conflictDup 6 8 8 10)
theorem t140822_ok : checkTreeNode 12 85 12 [1,0,7,9,0,3,5,10,11,4,2] [] [] t140822 = true := by
  decide +kernel
def t140821 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t140821_ok : checkTreeNode 12 85 12 [1,0,7,9,11,3,5,10,0,4,2] [] [] t140821 = true := by
  decide +kernel
def t140820 : CertTree := (.conflictDup 1 3 5 8)
theorem t140820_ok : checkTreeNode 12 85 12 [1,11,7,9,0,3,5,10,0,4,2] [] [] t140820 = true := by
  decide +kernel
def t140819 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140819_ok : checkTreeNode 12 85 12 [1,0,7,9,0,3,5,10,0,4,2] [11] [] t140819 = true := by
  decide +kernel
def t140818 : CertTree := (.branch false t174573 [(4,t174574),(7,t174575),(8,t174576)])
theorem t140818_ok : checkTreeNode 12 85 12 [1,10,7,9,0,3,5,0,0,4,2] [] [] t140818 = true := by
  dsimp only [t140818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174573_ok,t174574_ok,t174575_ok,t174576_ok]
  decide +kernel
def t140817 : CertTree := (.conflictDup 0 3 8 11)
theorem t140817_ok : checkTreeNode 12 85 12 [1,9,7,0,0,3,5,0,11,4,2] [] [] t140817 = true := by
  decide +kernel
def t140816 : CertTree := (.conflictDup 1 3 6 8)
theorem t140816_ok : checkTreeNode 12 85 12 [1,9,7,0,0,3,5,11,0,4,2] [] [] t140816 = true := by
  decide +kernel
def t140815 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t140815_ok : checkTreeNode 12 85 12 [1,9,7,0,11,3,5,0,0,4,2] [] [] t140815 = true := by
  decide +kernel
def t140814 : CertTree := (.branch false t174569 [(4,t174570),(7,t174571),(8,t174572)])
theorem t140814_ok : checkTreeNode 12 85 12 [1,9,7,11,0,3,5,0,0,4,2] [] [] t140814 = true := by
  dsimp only [t140814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174569_ok,t174570_ok,t174571_ok,t174572_ok]
  decide +kernel
def t140813 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t140813_ok : checkTreeNode 12 85 12 [1,9,7,0,0,3,5,0,0,4,2] [11] [] t140813 = true := by
  decide +kernel
def t102293 : CertTree := (.branch false t141304 [(3,t141305),(5,t141306),(7,t141307),(9,t141308)])
theorem t102293_ok : checkTreeNode 12 85 11 [1,5,4,0,8,0,3,0,7,0,2] [] [] t102293 = true := by
  dsimp only [t102293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141304_ok,t141305_ok,t141306_ok,t141307_ok,t141308_ok]
  decide +kernel
def t102292 : CertTree := (.branch false t141299 [(3,t141300),(5,t141301),(7,t141302),(9,t141303)])
theorem t102292_ok : checkTreeNode 12 85 11 [1,5,4,0,7,0,3,0,8,0,2] [] [] t102292 = true := by
  dsimp only [t102292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141299_ok,t141300_ok,t141301_ok,t141302_ok,t141303_ok]
  decide +kernel
def t102015 : CertTree := (.conflictDup 2 4 7 9)
theorem t102015_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,0,10,5,4,2] [] [] t102015 = true := by
  decide +kernel
def t102014 : CertTree := (.advance 8 11 t140932)
theorem t102014_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,10,0,5,4,2] [] [] t102014 = true := by
  dsimp only [t102014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140932_ok]
  decide +kernel
def t102013 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t102013_ok : checkTreeNode 12 85 11 [1,0,8,7,10,3,0,0,5,4,2] [] [] t102013 = true := by
  decide +kernel
def t102012 : CertTree := (.conflictDup 0 2 8 11)
theorem t102012_ok : checkTreeNode 12 85 11 [1,10,8,7,0,3,0,0,5,4,2] [] [] t102012 = true := by
  decide +kernel
def t102011 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t102011_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,0,0,5,4,2] [10] [] t102011 = true := by
  decide +kernel
def t102010 : CertTree := (.conflictDup 2 4 7 9)
theorem t102010_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,0,10,5,4,2] [] [] t102010 = true := by
  decide +kernel
def t102009 : CertTree := (.advance 8 11 t140931)
theorem t102009_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,10,0,5,4,2] [] [] t102009 = true := by
  dsimp only [t102009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140931_ok]
  decide +kernel
def t102008 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t102008_ok : checkTreeNode 12 85 11 [1,0,7,8,10,3,0,0,5,4,2] [] [] t102008 = true := by
  decide +kernel
def t102007 : CertTree := (.conflictDup 0 2 8 11)
theorem t102007_ok : checkTreeNode 12 85 11 [1,10,7,8,0,3,0,0,5,4,2] [] [] t102007 = true := by
  decide +kernel
def t102006 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t102006_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,0,0,5,4,2] [10] [] t102006 = true := by
  decide +kernel
def t101957 : CertTree := (.conflictDup 6 8 8 11)
theorem t101957_ok : checkTreeNode 12 85 11 [1,0,0,7,0,3,5,10,9,4,2] [] [] t101957 = true := by
  decide +kernel
def t101956 : CertTree := (.conflictDup 4 6 8 10)
theorem t101956_ok : checkTreeNode 12 85 11 [1,0,0,7,10,3,5,0,9,4,2] [] [] t101956 = true := by
  decide +kernel
def t101955 : CertTree := (.branch false t140846 [(1,t140847),(4,t140848),(7,t140849)])
theorem t101955_ok : checkTreeNode 12 85 11 [1,0,10,7,0,3,5,0,9,4,2] [] [] t101955 = true := by
  dsimp only [t101955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140846_ok,t140847_ok,t140848_ok,t140849_ok]
  decide +kernel
def t101954 : CertTree := (.advance 0 2 t140845)
theorem t101954_ok : checkTreeNode 12 85 11 [1,10,0,7,0,3,5,0,9,4,2] [] [] t101954 = true := by
  dsimp only [t101954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140845_ok]
  decide +kernel
def t101953 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t101953_ok : checkTreeNode 12 85 11 [1,0,0,7,0,3,5,0,9,4,2] [10] [] t101953 = true := by
  decide +kernel
def t101952 : CertTree := (.conflictDup 2 4 8 11)
theorem t101952_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,0,10,4,2] [] [] t101952 = true := by
  decide +kernel
def t101951 : CertTree := (.branch false t140841 [(1,t140842),(4,t140843),(8,t140844)])
theorem t101951_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,10,0,4,2] [] [] t101951 = true := by
  dsimp only [t101951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140841_ok,t140842_ok,t140843_ok,t140844_ok]
  decide +kernel
def t101950 : CertTree := (.dual 10002 [(167,p 0x5d72d07168309414420821031e3882),(333,p 0x2eb96838b4184a0a21041a3082),(1167,p 0x5d121070e1882)] [])
theorem t101950_ok : checkTreeNode 12 85 11 [1,0,9,7,10,3,5,0,0,4,2] [] [] t101950 = true := by
  decide +kernel
def t101949 : CertTree := (.advance 0 2 t140840)
theorem t101949_ok : checkTreeNode 12 85 11 [1,10,9,7,0,3,5,0,0,4,2] [] [] t101949 = true := by
  dsimp only [t101949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140840_ok]
  decide +kernel
def t101948 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101948_ok : checkTreeNode 12 85 11 [1,0,9,7,0,3,5,0,0,4,2] [10] [] t101948 = true := by
  decide +kernel
def t101947 : CertTree := (.branch false t140835 [(2,t140836),(4,t140837),(7,t140838),(8,t140839)])
theorem t101947_ok : checkTreeNode 12 85 11 [1,9,0,7,0,3,5,0,0,4,2] [] [] t101947 = true := by
  dsimp only [t101947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140835_ok,t140836_ok,t140837_ok,t140838_ok,t140839_ok]
  decide +kernel
def t101946 : CertTree := (.conflictDup 6 8 8 11)
theorem t101946_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,10,9,4,2] [] [] t101946 = true := by
  decide +kernel
def t101945 : CertTree := (.conflictDup 4 6 8 10)
theorem t101945_ok : checkTreeNode 12 85 11 [1,0,7,0,10,3,5,0,9,4,2] [] [] t101945 = true := by
  decide +kernel
def t101944 : CertTree := (.branch false t140831 [(1,t140832),(4,t140833),(7,t140834)])
theorem t101944_ok : checkTreeNode 12 85 11 [1,0,7,10,0,3,5,0,9,4,2] [] [] t101944 = true := by
  dsimp only [t101944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140831_ok,t140832_ok,t140833_ok,t140834_ok]
  decide +kernel
def t101943 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t101943_ok : checkTreeNode 12 85 11 [1,10,7,0,0,3,5,0,9,4,2] [] [] t101943 = true := by
  decide +kernel
def t101942 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t101942_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,0,9,4,2] [10] [] t101942 = true := by
  decide +kernel
def t101941 : CertTree := (.conflictDup 6 8 8 10)
theorem t101941_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,9,10,4,2] [] [] t101941 = true := by
  decide +kernel
def t101940 : CertTree := (.branch false t140827 [(1,t140828),(3,t140829),(8,t140830)])
theorem t101940_ok : checkTreeNode 12 85 11 [1,0,7,0,10,3,5,9,0,4,2] [] [] t101940 = true := by
  dsimp only [t101940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140827_ok,t140828_ok,t140829_ok,t140830_ok]
  decide +kernel
def t101939 : CertTree := (.conflictDup 2 4 5 8)
theorem t101939_ok : checkTreeNode 12 85 11 [1,0,7,10,0,3,5,9,0,4,2] [] [] t101939 = true := by
  decide +kernel
def t101938 : CertTree := (.conflictDup 1 3 5 8)
theorem t101938_ok : checkTreeNode 12 85 11 [1,10,7,0,0,3,5,9,0,4,2] [] [] t101938 = true := by
  decide +kernel
def t101937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t101937_ok : checkTreeNode 12 85 11 [1,0,7,0,0,3,5,9,0,4,2] [10] [] t101937 = true := by
  decide +kernel
def t101936 : CertTree := (.branch false t140823 [(1,t140824),(3,t140825),(7,t140826)])
theorem t101936_ok : checkTreeNode 12 85 11 [1,0,7,0,9,3,5,0,10,4,2] [] [] t101936 = true := by
  dsimp only [t101936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140823_ok,t140824_ok,t140825_ok,t140826_ok]
  decide +kernel
def t101935 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d261692911c831a3082),(1667,p 0x16948b10830e1882)] [])
theorem t101935_ok : checkTreeNode 12 85 11 [1,0,7,0,9,3,5,10,0,4,2] [] [] t101935 = true := by
  decide +kernel
def t101934 : CertTree := (.conflictDup 2 4 4 7)
theorem t101934_ok : checkTreeNode 12 85 11 [1,0,7,10,9,3,5,0,0,4,2] [] [] t101934 = true := by
  decide +kernel
def t101933 : CertTree := (.conflictDup 1 3 4 7)
theorem t101933_ok : checkTreeNode 12 85 11 [1,10,7,0,9,3,5,0,0,4,2] [] [] t101933 = true := by
  decide +kernel
def t101932 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t101932_ok : checkTreeNode 12 85 11 [1,0,7,0,9,3,5,0,0,4,2] [10] [] t101932 = true := by
  decide +kernel
def t101931 : CertTree := (.conflictDup 2 4 8 11)
theorem t101931_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,0,10,4,2] [] [] t101931 = true := by
  decide +kernel
def t101930 : CertTree := (.branch false t140819 [(1,t140820),(4,t140821),(8,t140822)])
theorem t101930_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,10,0,4,2] [] [] t101930 = true := by
  dsimp only [t101930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140819_ok,t140820_ok,t140821_ok,t140822_ok]
  decide +kernel
def t101929 : CertTree := (.dual 10002 [(167,p 0x5d72d07168309414420821031e3882),(333,p 0x2eb96838b4184a0a21041a3082),(1167,p 0x5d121070e1882)] [])
theorem t101929_ok : checkTreeNode 12 85 11 [1,0,7,9,10,3,5,0,0,4,2] [] [] t101929 = true := by
  decide +kernel
def t101928 : CertTree := (.advance 0 2 t140818)
theorem t101928_ok : checkTreeNode 12 85 11 [1,10,7,9,0,3,5,0,0,4,2] [] [] t101928 = true := by
  dsimp only [t101928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140818_ok]
  decide +kernel
def t101927 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101927_ok : checkTreeNode 12 85 11 [1,0,7,9,0,3,5,0,0,4,2] [10] [] t101927 = true := by
  decide +kernel
def t101926 : CertTree := (.branch false t140813 [(3,t140814),(4,t140815),(7,t140816),(8,t140817)])
theorem t101926_ok : checkTreeNode 12 85 11 [1,9,7,0,0,3,5,0,0,4,2] [] [] t101926 = true := by
  dsimp only [t101926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140813_ok,t140814_ok,t140815_ok,t140816_ok,t140817_ok]
  decide +kernel
def t64250 : CertTree := (.advance 0 3 t102293)
theorem t64250_ok : checkTreeNode 12 85 10 [1,5,4,0,8,0,3,0,7,0,2] [] [] t64250 = true := by
  dsimp only [t64250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102293_ok]
  decide +kernel
def t64249 : CertTree := (.advance 0 3 t102292)
theorem t64249_ok : checkTreeNode 12 85 10 [1,5,4,0,7,0,3,0,8,0,2] [] [] t64249 = true := by
  dsimp only [t64249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102292_ok]
  decide +kernel
def t64015 : CertTree := (.branch false t102011 [(1,t102012),(4,t102013),(6,t102014),(7,t102015)])
theorem t64015_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,0,0,5,4,2] [] [] t64015 = true := by
  dsimp only [t64015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102011_ok,t102012_ok,t102013_ok,t102014_ok,t102015_ok]
  decide +kernel
def t64014 : CertTree := (.branch false t102006 [(1,t102007),(4,t102008),(6,t102009),(7,t102010)])
theorem t64014_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,0,0,5,4,2] [] [] t64014 = true := by
  dsimp only [t64014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102006_ok,t102007_ok,t102008_ok,t102009_ok,t102010_ok]
  decide +kernel
def t63959 : CertTree := (.branch false t101953 [(1,t101954),(2,t101955),(4,t101956),(7,t101957)])
theorem t63959_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,0,9,4,2] [] [] t63959 = true := by
  dsimp only [t63959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101953_ok,t101954_ok,t101955_ok,t101956_ok,t101957_ok]
  decide +kernel
def t63958 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829079a3082),(625,p 0xb96940b49c5a4c4482907922082),(1667,p 0x38a1082)] [])
theorem t63958_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,9,0,4,2] [] [] t63958 = true := by
  decide +kernel
def t63957 : CertTree := (.dual 10001 [(250,p 0xbae5a0e2d0616828941079e3882),(1417,p 0x2e890838841848e1882),(583,p 0x1744841c38a1082),(83,p 0x21080a1082)] [])
theorem t63957_ok : checkTreeNode 12 85 10 [1,0,0,7,9,3,5,0,0,4,2] [] [] t63957 = true := by
  decide +kernel
def t63956 : CertTree := (.branch false t101948 [(1,t101949),(4,t101950),(7,t101951),(8,t101952)])
theorem t63956_ok : checkTreeNode 12 85 10 [1,0,9,7,0,3,5,0,0,4,2] [] [] t63956 = true := by
  dsimp only [t63956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101948_ok,t101949_ok,t101950_ok,t101951_ok,t101952_ok]
  decide +kernel
def t63955 : CertTree := (.advance 0 2 t101947)
theorem t63955_ok : checkTreeNode 12 85 10 [1,9,0,7,0,3,5,0,0,4,2] [] [] t63955 = true := by
  dsimp only [t63955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101947_ok]
  decide +kernel
def t63954 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63954_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,5,0,0,4,2] [9] [] t63954 = true := by
  decide +kernel
def t63953 : CertTree := (.branch false t101942 [(1,t101943),(3,t101944),(4,t101945),(7,t101946)])
theorem t63953_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,0,9,4,2] [] [] t63953 = true := by
  dsimp only [t63953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101942_ok,t101943_ok,t101944_ok,t101945_ok,t101946_ok]
  decide +kernel
def t63952 : CertTree := (.branch false t101937 [(1,t101938),(3,t101939),(4,t101940),(8,t101941)])
theorem t63952_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,9,0,4,2] [] [] t63952 = true := by
  dsimp only [t63952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101937_ok,t101938_ok,t101939_ok,t101940_ok,t101941_ok]
  decide +kernel
def t63951 : CertTree := (.branch false t101932 [(1,t101933),(3,t101934),(7,t101935),(8,t101936)])
theorem t63951_ok : checkTreeNode 12 85 10 [1,0,7,0,9,3,5,0,0,4,2] [] [] t63951 = true := by
  dsimp only [t63951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101932_ok,t101933_ok,t101934_ok,t101935_ok,t101936_ok]
  decide +kernel
def t63950 : CertTree := (.branch false t101927 [(1,t101928),(4,t101929),(7,t101930),(8,t101931)])
theorem t63950_ok : checkTreeNode 12 85 10 [1,0,7,9,0,3,5,0,0,4,2] [] [] t63950 = true := by
  dsimp only [t63950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101927_ok,t101928_ok,t101929_ok,t101930_ok,t101931_ok]
  decide +kernel
def t63949 : CertTree := (.advance 0 2 t101926)
theorem t63949_ok : checkTreeNode 12 85 10 [1,9,7,0,0,3,5,0,0,4,2] [] [] t63949 = true := by
  dsimp only [t63949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101926_ok]
  decide +kernel
def t63948 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63948_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,5,0,0,4,2] [9] [] t63948 = true := by
  decide +kernel
def t34338 : CertTree := (.conflictDup 0 3 9 11)
theorem t34338_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,3,0,7,8,2] [] [] t34338 = true := by
  decide +kernel
def t34337 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t34337_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,3,8,7,0,2] [] [] t34337 = true := by
  decide +kernel
def t34336 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a9421081a2108)] [])
theorem t34336_ok : checkTreeNode 12 85 9 [1,5,4,0,0,8,3,0,7,0,2] [] [] t34336 = true := by
  decide +kernel
def t34335 : CertTree := (.advance 1 3 t64250)
theorem t34335_ok : checkTreeNode 12 85 9 [1,5,4,0,8,0,3,0,7,0,2] [] [] t34335 = true := by
  dsimp only [t34335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64250_ok]
  decide +kernel
def t34334 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34334_ok : checkTreeNode 12 85 9 [1,5,4,8,0,0,3,0,7,0,2] [] [] t34334 = true := by
  decide +kernel
def t34333 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34333_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,3,0,7,0,2] [8] [] t34333 = true := by
  decide +kernel
def t34332 : CertTree := (.conflictDup 0 3 9 11)
theorem t34332_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,3,0,0,8,2] [] [] t34332 = true := by
  decide +kernel
def t34331 : CertTree := (.advance 1 3 t64249)
theorem t34331_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,3,0,8,0,2] [] [] t34331 = true := by
  dsimp only [t34331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64249_ok]
  decide +kernel
def t34330 : CertTree := (.dual 10002 [(1667,p 0x175c94a04a4e44731458a41842082102),(833,p 0x5c94a4398c),(833,p 0x2e4a52)] [])
theorem t34330_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,3,8,0,0,2] [] [] t34330 = true := by
  decide +kernel
def t34329 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t34329_ok : checkTreeNode 12 85 9 [1,5,4,0,7,8,3,0,0,0,2] [] [] t34329 = true := by
  decide +kernel
def t34328 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34328_ok : checkTreeNode 12 85 9 [1,5,4,8,7,0,3,0,0,0,2] [] [] t34328 = true := by
  decide +kernel
def t34327 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34327_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,3,0,0,0,2] [8] [] t34327 = true := by
  decide +kernel
def t34170 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t34170_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,8,5,4,2] [] [] t34170 = true := by
  decide +kernel
def t34169 : CertTree := (.conflictDup 5 7 8 11)
theorem t34169_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,8,0,5,4,2] [] [] t34169 = true := by
  decide +kernel
def t34168 : CertTree := (.conflictDup 4 6 8 11)
theorem t34168_ok : checkTreeNode 12 85 9 [1,0,0,7,8,3,0,0,5,4,2] [] [] t34168 = true := by
  decide +kernel
def t34167 : CertTree := (.advance 8 10 t64015)
theorem t34167_ok : checkTreeNode 12 85 9 [1,0,8,7,0,3,0,0,5,4,2] [] [] t34167 = true := by
  dsimp only [t34167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64015_ok]
  decide +kernel
def t34166 : CertTree := (.conflictDup 0 2 8 10)
theorem t34166_ok : checkTreeNode 12 85 9 [1,8,0,7,0,3,0,0,5,4,2] [] [] t34166 = true := by
  decide +kernel
def t34165 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t34165_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,0,5,4,2] [8] [] t34165 = true := by
  decide +kernel
def t34164 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t34164_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,8,5,4,2] [] [] t34164 = true := by
  decide +kernel
def t34163 : CertTree := (.conflictDup 5 7 8 11)
theorem t34163_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,8,0,5,4,2] [] [] t34163 = true := by
  decide +kernel
def t34162 : CertTree := (.conflictDup 4 6 8 11)
theorem t34162_ok : checkTreeNode 12 85 9 [1,0,7,0,8,3,0,0,5,4,2] [] [] t34162 = true := by
  decide +kernel
def t34161 : CertTree := (.advance 8 10 t64014)
theorem t34161_ok : checkTreeNode 12 85 9 [1,0,7,8,0,3,0,0,5,4,2] [] [] t34161 = true := by
  dsimp only [t34161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64014_ok]
  decide +kernel
def t34160 : CertTree := (.conflictDup 0 2 8 10)
theorem t34160_ok : checkTreeNode 12 85 9 [1,8,7,0,0,3,0,0,5,4,2] [] [] t34160 = true := by
  decide +kernel
def t34159 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t34159_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,0,5,4,2] [8] [] t34159 = true := by
  decide +kernel
def t34133 : CertTree := (.branch false t63954 [(1,t63955),(2,t63956),(4,t63957),(7,t63958),(8,t63959)])
theorem t34133_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,5,0,0,4,2] [] [] t34133 = true := by
  dsimp only [t34133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63954_ok,t63955_ok,t63956_ok,t63957_ok,t63958_ok,t63959_ok]
  decide +kernel
def t34132 : CertTree := (.branch false t63948 [(1,t63949),(3,t63950),(4,t63951),(7,t63952),(8,t63953)])
theorem t34132_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,5,0,0,4,2] [] [] t34132 = true := by
  dsimp only [t34132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63948_ok,t63949_ok,t63950_ok,t63951_ok,t63952_ok,t63953_ok]
  decide +kernel
def t17297 : CertTree := (.conflictDup 1 3 9 11)
theorem t17297_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,3,0,0,7,2] [] [] t17297 = true := by
  decide +kernel
def t17296 : CertTree := (.branch false t34333 [(3,t34334),(4,t34335),(5,t34336),(7,t34337),(9,t34338)])
theorem t17296_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,3,0,7,0,2] [] [] t17296 = true := by
  dsimp only [t17296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34333_ok,t34334_ok,t34335_ok,t34336_ok,t34337_ok,t34338_ok]
  decide +kernel
def t17295 : CertTree := (.conflictDup 0 3 6 8)
theorem t17295_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,3,7,0,0,2] [] [] t17295 = true := by
  decide +kernel
def t17294 : CertTree := (.conflictDup 0 3 5 7)
theorem t17294_ok : checkTreeNode 12 85 8 [1,5,4,0,0,7,3,0,0,0,2] [] [] t17294 = true := by
  decide +kernel
def t17293 : CertTree := (.branch false t34327 [(3,t34328),(5,t34329),(7,t34330),(8,t34331),(9,t34332)])
theorem t17293_ok : checkTreeNode 12 85 8 [1,5,4,0,7,0,3,0,0,0,2] [] [] t17293 = true := by
  dsimp only [t17293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34327_ok,t34328_ok,t34329_ok,t34330_ok,t34331_ok,t34332_ok]
  decide +kernel
def t17292 : CertTree := (.dual 2 [(1,p 0x5d344841c7962948)] [])
theorem t17292_ok : checkTreeNode 12 85 8 [1,5,4,7,0,0,3,0,0,0,2] [] [] t17292 = true := by
  decide +kernel
def t17291 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a278c41852082902),(1,p 0x5d75c941c89e68a41842082102),(2,p 0x5d75c841c89e68841842082102),(3,p 0x5d744841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t17291_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,3,0,0,0,2] [7] [] t17291 = true := by
  decide +kernel
def t17241 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t17241_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,7,5,4,2] [] [] t17241 = true := by
  decide +kernel
def t17240 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t17240_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,7,0,5,4,2] [] [] t17240 = true := by
  decide +kernel
def t17239 : CertTree := (.dual 10007 [(132,p 0xbae59cc2ce52279a3082),(789,p 0xba239cc1ce51a48e1882),(1053,p 0xa9e39cc1ce51a48e1882),(658,p 0x44f1ce61238a1082)] [])
theorem t17239_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,0,0,5,4,2] [] [] t17239 = true := by
  decide +kernel
def t17238 : CertTree := (.branch false t34165 [(1,t34166),(2,t34167),(4,t34168),(6,t34169),(7,t34170)])
theorem t17238_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,0,0,5,4,2] [] [] t17238 = true := by
  dsimp only [t17238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34165_ok,t34166_ok,t34167_ok,t34168_ok,t34169_ok,t34170_ok]
  decide +kernel
def t17237 : CertTree := (.branch false t34159 [(1,t34160),(3,t34161),(4,t34162),(6,t34163),(7,t34164)])
theorem t17237_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,0,0,5,4,2] [] [] t17237 = true := by
  dsimp only [t17237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34159_ok,t34160_ok,t34161_ok,t34162_ok,t34163_ok,t34164_ok]
  decide +kernel
def t17236 : CertTree := (.dual 2 [(1,p 0x113c739859218c6),(1,p 0x842059218c6)] [])
theorem t17236_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,0,0,5,4,2] [] [] t17236 = true := by
  decide +kernel
def t17235 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t17235_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,0,5,4,2] [7] [] t17235 = true := by
  decide +kernel
def t17227 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t17227_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,0,7,4,2] [] [] t17227 = true := by
  decide +kernel
def t17226 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t17226_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,7,0,4,2] [] [] t17226 = true := by
  decide +kernel
def t17225 : CertTree := (.dual 10005 [(417,p 0x175cb41c5a0c2d052279a3082),(277,p 0x5d121071a48e1882),(278,p 0x1721081638a1082),(2084,p 0x1321081238a1082),(1111,p 0x18c6)] [])
theorem t17225_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,5,0,0,4,2] [] [] t17225 = true := by
  decide +kernel
def t17224 : CertTree := (.advance 5 7 t34133)
theorem t17224_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,5,0,0,4,2] [] [] t17224 = true := by
  dsimp only [t17224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34133_ok]
  decide +kernel
def t17223 : CertTree := (.advance 5 7 t34132)
theorem t17223_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,5,0,0,4,2] [] [] t17223 = true := by
  dsimp only [t17223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34132_ok]
  decide +kernel
def t17222 : CertTree := (.conflictDup 0 2 5 7)
theorem t17222_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,5,0,0,4,2] [] [] t17222 = true := by
  decide +kernel
def t17221 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t17221_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,5,0,0,4,2] [7] [] t17221 = true := by
  decide +kernel
def t8043 : CertTree := (.branch false t17291 [(3,t17292),(4,t17293),(5,t17294),(7,t17295),(8,t17296),(9,t17297)])
theorem t8043_ok : checkTreeNode 12 85 7 [1,5,4,0,0,0,3,0,0,0,2] [] [] t8043 = true := by
  dsimp only [t8043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17291_ok,t17292_ok,t17293_ok,t17294_ok,t17295_ok,t17296_ok,t17297_ok]
  decide +kernel
def t8034 : CertTree := (.branch false t17235 [(1,t17236),(2,t17237),(3,t17238),(4,t17239),(6,t17240),(7,t17241)])
theorem t8034_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,0,5,4,2] [] [] t8034 = true := by
  dsimp only [t8034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17235_ok,t17236_ok,t17237_ok,t17238_ok,t17239_ok,t17240_ok,t17241_ok]
  decide +kernel
def t8032 : CertTree := (.branch false t17221 [(1,t17222),(2,t17223),(3,t17224),(4,t17225),(7,t17226),(8,t17227)])
theorem t8032_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,0,4,2] [] [] t8032 = true := by
  dsimp only [t8032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17221_ok,t17222_ok,t17223_ok,t17224_ok,t17225_ok,t17226_ok,t17227_ok]
  decide +kernel
def t3069 : CertTree := (.advance 0 2 t8043)
theorem t3069_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,3,0,0,0,2] [] [] t3069 = true := by
  dsimp only [t3069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8043_ok]
  decide +kernel
def t3068 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3068_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,0,0,2] [5] [] t3068 = true := by
  decide +kernel
def t3066 : CertTree := (.advance 9 11 t8034)
theorem t3066_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,5,4,2] [] [] t3066 = true := by
  dsimp only [t3066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8034_ok]
  decide +kernel
def t3064 : CertTree := (.advance 9 11 t8032)
theorem t3064_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,0,0,4,2] [] [] t3064 = true := by
  dsimp only [t3064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8032_ok]
  decide +kernel
end Pure12L85
