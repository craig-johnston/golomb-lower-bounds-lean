import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210617 : CertTree := (.conflictDup 0 3 6 8)
theorem t210617_ok : checkTreeNode 12 85 17 [1,11,10,4,0,3,6,16,8,5,2] [] [] t210617 = true := by
  decide +kernel
def t210616 : CertTree := (.conflictDup 1 4 4 7)
theorem t210616_ok : checkTreeNode 12 85 17 [1,11,10,4,16,3,6,0,8,5,2] [] [] t210616 = true := by
  decide +kernel
def t210615 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210615_ok : checkTreeNode 12 85 17 [1,11,10,4,0,3,6,0,8,5,2] [16] [] t210615 = true := by
  decide +kernel
def t209422 : CertTree := (.branch false t210615 [(4,t210616),(7,t210617)])
theorem t209422_ok : checkTreeNode 12 85 16 [1,11,10,4,0,3,6,0,8,5,2] [] [] t209422 = true := by
  dsimp only [t209422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210615_ok,t210616_ok,t210617_ok]
  decide +kernel
def t209421 : CertTree := (.conflictDup 0 4 6 8)
theorem t209421_ok : checkTreeNode 12 85 16 [1,12,6,4,0,3,8,15,9,5,2] [] [] t209421 = true := by
  decide +kernel
def t209420 : CertTree := (.conflictDup 1 3 4 6)
theorem t209420_ok : checkTreeNode 12 85 16 [1,12,6,4,15,3,8,0,9,5,2] [] [] t209420 = true := by
  decide +kernel
def t209419 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209419_ok : checkTreeNode 12 85 16 [1,12,6,4,0,3,8,0,9,5,2] [15] [] t209419 = true := by
  decide +kernel
def t205512 : CertTree := (.conflictDup 3 6 7 10)
theorem t205512_ok : checkTreeNode 12 85 15 [1,8,0,4,14,3,12,10,6,5,2] [] [] t205512 = true := by
  decide +kernel
def t205511 : CertTree := (.conflictDup 0 3 7 11)
theorem t205511_ok : checkTreeNode 12 85 15 [1,8,14,4,0,3,12,10,6,5,2] [] [] t205511 = true := by
  decide +kernel
def t205510 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205510_ok : checkTreeNode 12 85 15 [1,8,0,4,0,3,12,10,6,5,2] [14] [] t205510 = true := by
  decide +kernel
def t205509 : CertTree := (.conflictDup 6 8 8 11)
theorem t205509_ok : checkTreeNode 12 85 15 [1,9,0,4,8,3,14,6,13,5,2] [] [] t205509 = true := by
  decide +kernel
def t205508 : CertTree := (.conflictDup 2 4 8 10)
theorem t205508_ok : checkTreeNode 12 85 15 [1,9,14,4,8,3,0,6,13,5,2] [] [] t205508 = true := by
  decide +kernel
def t205507 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205507_ok : checkTreeNode 12 85 15 [1,9,0,4,8,3,0,6,13,5,2] [14] [] t205507 = true := by
  decide +kernel
def t205506 : CertTree := (.advance 8 11 t209422)
theorem t205506_ok : checkTreeNode 12 85 15 [1,11,10,4,0,3,6,0,8,5,2] [] [] t205506 = true := by
  dsimp only [t205506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209422_ok]
  decide +kernel
def t205505 : CertTree := (.conflictDup 0 4 7 10)
theorem t205505_ok : checkTreeNode 12 85 15 [1,10,12,4,0,3,6,14,8,5,2] [] [] t205505 = true := by
  decide +kernel
def t205504 : CertTree := (.conflictDup 0 3 4 7)
theorem t205504_ok : checkTreeNode 12 85 15 [1,10,12,4,14,3,6,0,8,5,2] [] [] t205504 = true := by
  decide +kernel
def t205503 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205503_ok : checkTreeNode 12 85 15 [1,10,12,4,0,3,6,0,8,5,2] [14] [] t205503 = true := by
  decide +kernel
def t205502 : CertTree := (.branch false t209419 [(4,t209420),(7,t209421)])
theorem t205502_ok : checkTreeNode 12 85 15 [1,12,6,4,0,3,8,0,9,5,2] [] [] t205502 = true := by
  dsimp only [t205502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209419_ok,t209420_ok,t209421_ok]
  decide +kernel
def t205501 : CertTree := (.conflictDup 0 3 8 10)
theorem t205501_ok : checkTreeNode 12 85 15 [1,12,6,4,0,3,8,9,14,5,2] [] [] t205501 = true := by
  decide +kernel
def t205500 : CertTree := (.conflictDup 4 6 6 8)
theorem t205500_ok : checkTreeNode 12 85 15 [1,12,6,4,14,3,8,9,0,5,2] [] [] t205500 = true := by
  decide +kernel
def t205499 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205499_ok : checkTreeNode 12 85 15 [1,12,6,4,0,3,8,9,0,5,2] [14] [] t205499 = true := by
  decide +kernel
def t195185 : CertTree := (.branch false t205510 [(2,t205511),(4,t205512)])
theorem t195185_ok : checkTreeNode 12 85 14 [1,8,0,4,0,3,12,10,6,5,2] [] [] t195185 = true := by
  dsimp only [t195185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205510_ok,t205511_ok,t205512_ok]
  decide +kernel
def t195184 : CertTree := (.conflictDup 0 4 7 11)
theorem t195184_ok : checkTreeNode 12 85 14 [1,9,12,4,0,3,8,6,13,5,2] [] [] t195184 = true := by
  decide +kernel
def t195183 : CertTree := (.conflictDup 3 5 5 8)
theorem t195183_ok : checkTreeNode 12 85 14 [1,9,12,4,13,3,8,6,0,5,2] [] [] t195183 = true := by
  decide +kernel
def t195182 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195182_ok : checkTreeNode 12 85 14 [1,9,12,4,0,3,8,6,0,5,2] [13] [] t195182 = true := by
  decide +kernel
def t195181 : CertTree := (.branch false t205507 [(2,t205508),(6,t205509)])
theorem t195181_ok : checkTreeNode 12 85 14 [1,9,0,4,8,3,0,6,13,5,2] [] [] t195181 = true := by
  dsimp only [t195181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205507_ok,t205508_ok,t205509_ok]
  decide +kernel
def t195180 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t195180_ok : checkTreeNode 12 85 14 [1,9,0,4,8,3,13,6,0,5,2] [] [] t195180 = true := by
  decide +kernel
def t195179 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t195179_ok : checkTreeNode 12 85 14 [1,9,13,4,8,3,0,6,0,5,2] [] [] t195179 = true := by
  decide +kernel
def t195178 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195178_ok : checkTreeNode 12 85 14 [1,9,0,4,8,3,0,6,0,5,2] [13] [] t195178 = true := by
  decide +kernel
def t195177 : CertTree := (.advance 2 4 t205506)
theorem t195177_ok : checkTreeNode 12 85 14 [1,11,10,4,0,3,6,0,8,5,2] [] [] t195177 = true := by
  dsimp only [t195177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205506_ok]
  decide +kernel
def t195176 : CertTree := (.branch false t205503 [(4,t205504),(7,t205505)])
theorem t195176_ok : checkTreeNode 12 85 14 [1,10,12,4,0,3,6,0,8,5,2] [] [] t195176 = true := by
  dsimp only [t195176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205503_ok,t205504_ok,t205505_ok]
  decide +kernel
def t195175 : CertTree := (.conflictDup 1 3 8 10)
theorem t195175_ok : checkTreeNode 12 85 14 [1,10,8,4,0,3,6,0,13,5,2] [] [] t195175 = true := by
  decide +kernel
def t195174 : CertTree := (.conflictDup 0 3 6 8)
theorem t195174_ok : checkTreeNode 12 85 14 [1,10,8,4,0,3,6,13,0,5,2] [] [] t195174 = true := by
  decide +kernel
def t195173 : CertTree := (.conflictDup 1 4 4 7)
theorem t195173_ok : checkTreeNode 12 85 14 [1,10,8,4,13,3,6,0,0,5,2] [] [] t195173 = true := by
  decide +kernel
def t195172 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195172_ok : checkTreeNode 12 85 14 [1,10,8,4,0,3,6,0,0,5,2] [13] [] t195172 = true := by
  decide +kernel
def t195171 : CertTree := (.advance 8 10 t205502)
theorem t195171_ok : checkTreeNode 12 85 14 [1,12,6,4,0,3,8,0,9,5,2] [] [] t195171 = true := by
  dsimp only [t195171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205502_ok]
  decide +kernel
def t195170 : CertTree := (.branch false t205499 [(4,t205500),(8,t205501)])
theorem t195170_ok : checkTreeNode 12 85 14 [1,12,6,4,0,3,8,9,0,5,2] [] [] t195170 = true := by
  dsimp only [t195170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205499_ok,t205500_ok,t205501_ok]
  decide +kernel
def t174118 : CertTree := (.advance 8 11 t195185)
theorem t174118_ok : checkTreeNode 12 85 13 [1,8,0,4,0,3,12,10,6,5,2] [] [] t174118 = true := by
  dsimp only [t174118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195185_ok]
  decide +kernel
def t174117 : CertTree := (.conflictDup 3 5 7 9)
theorem t174117_ok : checkTreeNode 12 85 13 [1,8,0,4,12,3,0,10,6,5,2] [] [] t174117 = true := by
  decide +kernel
def t174116 : CertTree := (.conflictDup 0 3 7 10)
theorem t174116_ok : checkTreeNode 12 85 13 [1,8,12,4,0,3,0,10,6,5,2] [] [] t174116 = true := by
  decide +kernel
def t174115 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174115_ok : checkTreeNode 12 85 13 [1,8,0,4,0,3,0,10,6,5,2] [12] [] t174115 = true := by
  decide +kernel
def t174114 : CertTree := (.conflictDup 5 8 8 10)
theorem t174114_ok : checkTreeNode 12 85 13 [1,9,0,4,0,3,8,6,12,5,2] [] [] t174114 = true := by
  decide +kernel
def t174113 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t174113_ok : checkTreeNode 12 85 13 [1,9,0,4,12,3,8,6,0,5,2] [] [] t174113 = true := by
  decide +kernel
def t174112 : CertTree := (.branch false t195182 [(4,t195183),(8,t195184)])
theorem t174112_ok : checkTreeNode 12 85 13 [1,9,12,4,0,3,8,6,0,5,2] [] [] t174112 = true := by
  dsimp only [t174112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195182_ok,t195183_ok,t195184_ok]
  decide +kernel
def t174111 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174111_ok : checkTreeNode 12 85 13 [1,9,0,4,0,3,8,6,0,5,2] [12] [] t174111 = true := by
  decide +kernel
def t174110 : CertTree := (.branch false t195178 [(2,t195179),(6,t195180),(8,t195181)])
theorem t174110_ok : checkTreeNode 12 85 13 [1,9,0,4,8,3,0,6,0,5,2] [] [] t174110 = true := by
  dsimp only [t174110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195178_ok,t195179_ok,t195180_ok,t195181_ok]
  decide +kernel
def t174109 : CertTree := (.advance 8 10 t195177)
theorem t174109_ok : checkTreeNode 12 85 13 [1,11,10,4,0,3,6,0,8,5,2] [] [] t174109 = true := by
  dsimp only [t174109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195177_ok]
  decide +kernel
def t174108 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174108_ok : checkTreeNode 12 85 13 [1,10,0,4,0,3,6,12,8,5,2] [] [] t174108 = true := by
  decide +kernel
def t174107 : CertTree := (.conflictDup 4 6 8 11)
theorem t174107_ok : checkTreeNode 12 85 13 [1,10,0,4,12,3,6,0,8,5,2] [] [] t174107 = true := by
  decide +kernel
def t174106 : CertTree := (.advance 8 10 t195176)
theorem t174106_ok : checkTreeNode 12 85 13 [1,10,12,4,0,3,6,0,8,5,2] [] [] t174106 = true := by
  dsimp only [t174106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195176_ok]
  decide +kernel
def t174105 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174105_ok : checkTreeNode 12 85 13 [1,10,0,4,0,3,6,0,8,5,2] [12] [] t174105 = true := by
  decide +kernel
def t174104 : CertTree := (.branch false t195172 [(4,t195173),(7,t195174),(8,t195175)])
theorem t174104_ok : checkTreeNode 12 85 13 [1,10,8,4,0,3,6,0,0,5,2] [] [] t174104 = true := by
  dsimp only [t174104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195172_ok,t195173_ok,t195174_ok,t195175_ok]
  decide +kernel
def t174103 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t174103_ok : checkTreeNode 12 85 13 [1,0,6,4,0,3,8,12,9,5,2] [] [] t174103 = true := by
  decide +kernel
def t174102 : CertTree := (.conflictDup 3 5 8 11)
theorem t174102_ok : checkTreeNode 12 85 13 [1,0,6,4,12,3,8,0,9,5,2] [] [] t174102 = true := by
  decide +kernel
def t174101 : CertTree := (.advance 0 2 t195171)
theorem t174101_ok : checkTreeNode 12 85 13 [1,12,6,4,0,3,8,0,9,5,2] [] [] t174101 = true := by
  dsimp only [t174101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195171_ok]
  decide +kernel
def t174100 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174100_ok : checkTreeNode 12 85 13 [1,0,6,4,0,3,8,0,9,5,2] [12] [] t174100 = true := by
  decide +kernel
def t174099 : CertTree := (.conflictDup 6 8 8 10)
theorem t174099_ok : checkTreeNode 12 85 13 [1,0,6,4,0,3,8,9,12,5,2] [] [] t174099 = true := by
  decide +kernel
def t174098 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t174098_ok : checkTreeNode 12 85 13 [1,0,6,4,12,3,8,9,0,5,2] [] [] t174098 = true := by
  decide +kernel
def t174097 : CertTree := (.advance 0 2 t195170)
theorem t174097_ok : checkTreeNode 12 85 13 [1,12,6,4,0,3,8,9,0,5,2] [] [] t174097 = true := by
  dsimp only [t174097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195170_ok]
  decide +kernel
def t174096 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174096_ok : checkTreeNode 12 85 13 [1,0,6,4,0,3,8,9,0,5,2] [12] [] t174096 = true := by
  decide +kernel
def t140157 : CertTree := (.branch false t174115 [(2,t174116),(4,t174117),(6,t174118)])
theorem t140157_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,0,10,6,5,2] [] [] t140157 = true := by
  dsimp only [t140157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174115_ok,t174116_ok,t174117_ok,t174118_ok]
  decide +kernel
def t140156 : CertTree := (.branch false t174111 [(2,t174112),(4,t174113),(8,t174114)])
theorem t140156_ok : checkTreeNode 12 85 12 [1,9,0,4,0,3,8,6,0,5,2] [] [] t140156 = true := by
  dsimp only [t140156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174111_ok,t174112_ok,t174113_ok,t174114_ok]
  decide +kernel
def t140155 : CertTree := (.advance 3 5 t174110)
theorem t140155_ok : checkTreeNode 12 85 12 [1,9,0,4,8,3,0,6,0,5,2] [] [] t140155 = true := by
  dsimp only [t140155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174110_ok]
  decide +kernel
def t140154 : CertTree := (.conflictDup 0 3 8 11)
theorem t140154_ok : checkTreeNode 12 85 12 [1,9,8,4,0,3,0,6,11,5,2] [] [] t140154 = true := by
  decide +kernel
def t140153 : CertTree := (.conflictDup 1 3 6 8)
theorem t140153_ok : checkTreeNode 12 85 12 [1,9,8,4,0,3,11,6,0,5,2] [] [] t140153 = true := by
  decide +kernel
def t140152 : CertTree := (.conflictDup 0 3 3 6)
theorem t140152_ok : checkTreeNode 12 85 12 [1,9,8,4,11,3,0,6,0,5,2] [] [] t140152 = true := by
  decide +kernel
def t140151 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140151_ok : checkTreeNode 12 85 12 [1,9,8,4,0,3,0,6,0,5,2] [11] [] t140151 = true := by
  decide +kernel
def t140150 : CertTree := (.conflictDup 6 8 8 11)
theorem t140150_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,11,6,10,5,2] [] [] t140150 = true := by
  decide +kernel
def t140149 : CertTree := (.conflictDup 3 5 8 10)
theorem t140149_ok : checkTreeNode 12 85 12 [1,8,0,4,11,3,0,6,10,5,2] [] [] t140149 = true := by
  decide +kernel
def t140148 : CertTree := (.conflictDup 2 4 8 10)
theorem t140148_ok : checkTreeNode 12 85 12 [1,8,11,4,0,3,0,6,10,5,2] [] [] t140148 = true := by
  decide +kernel
def t140147 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140147_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,0,6,10,5,2] [11] [] t140147 = true := by
  decide +kernel
def t140146 : CertTree := (.conflictDup 6 8 8 10)
theorem t140146_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,10,6,11,5,2] [] [] t140146 = true := by
  decide +kernel
def t140145 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140145_ok : checkTreeNode 12 85 12 [1,8,0,4,11,3,10,6,0,5,2] [] [] t140145 = true := by
  decide +kernel
def t140144 : CertTree := (.conflictDup 1 3 5 8)
theorem t140144_ok : checkTreeNode 12 85 12 [1,8,11,4,0,3,10,6,0,5,2] [] [] t140144 = true := by
  decide +kernel
def t140143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140143_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,10,6,0,5,2] [11] [] t140143 = true := by
  decide +kernel
def t140142 : CertTree := (.conflictDup 3 6 7 9)
theorem t140142_ok : checkTreeNode 12 85 12 [1,8,0,4,10,3,0,6,11,5,2] [] [] t140142 = true := by
  decide +kernel
def t140141 : CertTree := (.conflictDup 3 6 6 8)
theorem t140141_ok : checkTreeNode 12 85 12 [1,8,0,4,10,3,11,6,0,5,2] [] [] t140141 = true := by
  decide +kernel
def t140140 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t140140_ok : checkTreeNode 12 85 12 [1,8,11,4,10,3,0,6,0,5,2] [] [] t140140 = true := by
  decide +kernel
def t140139 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140139_ok : checkTreeNode 12 85 12 [1,8,0,4,10,3,0,6,0,5,2] [11] [] t140139 = true := by
  decide +kernel
def t140138 : CertTree := (.conflictDup 1 3 8 11)
theorem t140138_ok : checkTreeNode 12 85 12 [1,8,10,4,0,3,0,6,11,5,2] [] [] t140138 = true := by
  decide +kernel
def t140137 : CertTree := (.conflictDup 2 4 5 7)
theorem t140137_ok : checkTreeNode 12 85 12 [1,8,10,4,0,3,11,6,0,5,2] [] [] t140137 = true := by
  decide +kernel
def t140136 : CertTree := (.conflictDup 2 4 4 6)
theorem t140136_ok : checkTreeNode 12 85 12 [1,8,10,4,11,3,0,6,0,5,2] [] [] t140136 = true := by
  decide +kernel
def t140135 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140135_ok : checkTreeNode 12 85 12 [1,8,10,4,0,3,0,6,0,5,2] [11] [] t140135 = true := by
  decide +kernel
def t140134 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140134_ok : checkTreeNode 12 85 12 [1,0,10,4,0,3,6,11,8,5,2] [] [] t140134 = true := by
  decide +kernel
def t140133 : CertTree := (.conflictDup 3 5 8 11)
theorem t140133_ok : checkTreeNode 12 85 12 [1,0,10,4,11,3,6,0,8,5,2] [] [] t140133 = true := by
  decide +kernel
def t140132 : CertTree := (.advance 0 2 t174109)
theorem t140132_ok : checkTreeNode 12 85 12 [1,11,10,4,0,3,6,0,8,5,2] [] [] t140132 = true := by
  dsimp only [t140132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174109_ok]
  decide +kernel
def t140131 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140131_ok : checkTreeNode 12 85 12 [1,0,10,4,0,3,6,0,8,5,2] [11] [] t140131 = true := by
  decide +kernel
def t140130 : CertTree := (.branch false t174105 [(2,t174106),(4,t174107),(7,t174108)])
theorem t140130_ok : checkTreeNode 12 85 12 [1,10,0,4,0,3,6,0,8,5,2] [] [] t140130 = true := by
  dsimp only [t140130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174105_ok,t174106_ok,t174107_ok,t174108_ok]
  decide +kernel
def t140129 : CertTree := (.conflictDup 6 8 8 11)
theorem t140129_ok : checkTreeNode 12 85 12 [1,0,8,4,0,3,6,11,10,5,2] [] [] t140129 = true := by
  decide +kernel
def t140128 : CertTree := (.conflictDup 3 5 8 10)
theorem t140128_ok : checkTreeNode 12 85 12 [1,0,8,4,11,3,6,0,10,5,2] [] [] t140128 = true := by
  decide +kernel
def t140127 : CertTree := (.conflictDup 0 2 2 4)
theorem t140127_ok : checkTreeNode 12 85 12 [1,11,8,4,0,3,6,0,10,5,2] [] [] t140127 = true := by
  decide +kernel
def t140126 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140126_ok : checkTreeNode 12 85 12 [1,0,8,4,0,3,6,0,10,5,2] [11] [] t140126 = true := by
  decide +kernel
def t140125 : CertTree := (.conflictDup 6 8 8 10)
theorem t140125_ok : checkTreeNode 12 85 12 [1,0,8,4,0,3,6,10,11,5,2] [] [] t140125 = true := by
  decide +kernel
def t140124 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t140124_ok : checkTreeNode 12 85 12 [1,0,8,4,11,3,6,10,0,5,2] [] [] t140124 = true := by
  decide +kernel
def t140123 : CertTree := (.conflictDup 1 3 5 8)
theorem t140123_ok : checkTreeNode 12 85 12 [1,11,8,4,0,3,6,10,0,5,2] [] [] t140123 = true := by
  decide +kernel
def t140122 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140122_ok : checkTreeNode 12 85 12 [1,0,8,4,0,3,6,10,0,5,2] [11] [] t140122 = true := by
  decide +kernel
def t140121 : CertTree := (.advance 2 4 t174104)
theorem t140121_ok : checkTreeNode 12 85 12 [1,10,8,4,0,3,6,0,0,5,2] [] [] t140121 = true := by
  dsimp only [t140121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174104_ok]
  decide +kernel
def t140120 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t140120_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,9,11,8,5,2] [] [] t140120 = true := by
  decide +kernel
def t140119 : CertTree := (.conflictDup 3 5 8 11)
theorem t140119_ok : checkTreeNode 12 85 12 [1,0,6,4,11,3,9,0,8,5,2] [] [] t140119 = true := by
  decide +kernel
def t140118 : CertTree := (.conflictDup 0 2 5 7)
theorem t140118_ok : checkTreeNode 12 85 12 [1,11,6,4,0,3,9,0,8,5,2] [] [] t140118 = true := by
  decide +kernel
def t140117 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140117_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,9,0,8,5,2] [11] [] t140117 = true := by
  decide +kernel
def t140116 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t140116_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,9,8,11,5,2] [] [] t140116 = true := by
  decide +kernel
def t140115 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t140115_ok : checkTreeNode 12 85 12 [1,0,6,4,11,3,9,8,0,5,2] [] [] t140115 = true := by
  decide +kernel
def t140114 : CertTree := (.conflictDup 1 3 6 8)
theorem t140114_ok : checkTreeNode 12 85 12 [1,11,6,4,0,3,9,8,0,5,2] [] [] t140114 = true := by
  decide +kernel
def t140113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140113_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,9,8,0,5,2] [11] [] t140113 = true := by
  decide +kernel
def t140112 : CertTree := (.branch false t174100 [(1,t174101),(4,t174102),(7,t174103)])
theorem t140112_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,8,0,9,5,2] [] [] t140112 = true := by
  dsimp only [t140112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174100_ok,t174101_ok,t174102_ok,t174103_ok]
  decide +kernel
def t140111 : CertTree := (.branch false t174096 [(1,t174097),(4,t174098),(8,t174099)])
theorem t140111_ok : checkTreeNode 12 85 12 [1,0,6,4,0,3,8,9,0,5,2] [] [] t140111 = true := by
  dsimp only [t140111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174096_ok,t174097_ok,t174098_ok,t174099_ok]
  decide +kernel
def t101304 : CertTree := (.advance 8 10 t140157)
theorem t101304_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,10,6,5,2] [] [] t101304 = true := by
  dsimp only [t101304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140157_ok]
  decide +kernel
def t101303 : CertTree := (.conflictDup 5 7 8 11)
theorem t101303_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,10,0,6,5,2] [] [] t101303 = true := by
  decide +kernel
def t101302 : CertTree := (.conflictDup 4 6 8 11)
theorem t101302_ok : checkTreeNode 12 85 11 [1,8,0,4,10,3,0,0,6,5,2] [] [] t101302 = true := by
  decide +kernel
def t101301 : CertTree := (.dual 10000 [(833,p 0x5d120e61a3148),(1667,p 0x4cf1ce61a3148),(1667,p 0x89e39cc)] [])
theorem t101301_ok : checkTreeNode 12 85 11 [1,8,10,4,0,3,0,0,6,5,2] [] [] t101301 = true := by
  decide +kernel
def t101300 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101300_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,0,6,5,2] [10] [] t101300 = true := by
  decide +kernel
def t101299 : CertTree := (.conflictDup 5 8 8 11)
theorem t101299_ok : checkTreeNode 12 85 11 [1,0,9,4,0,3,8,6,10,5,2] [] [] t101299 = true := by
  decide +kernel
def t101298 : CertTree := (.conflictDup 3 5 6 8)
theorem t101298_ok : checkTreeNode 12 85 11 [1,0,9,4,10,3,8,6,0,5,2] [] [] t101298 = true := by
  decide +kernel
def t101297 : CertTree := (.conflictDup 0 2 5 7)
theorem t101297_ok : checkTreeNode 12 85 11 [1,10,9,4,0,3,8,6,0,5,2] [] [] t101297 = true := by
  decide +kernel
def t101296 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101296_ok : checkTreeNode 12 85 11 [1,0,9,4,0,3,8,6,0,5,2] [10] [] t101296 = true := by
  decide +kernel
def t101295 : CertTree := (.advance 5 7 t140156)
theorem t101295_ok : checkTreeNode 12 85 11 [1,9,0,4,0,3,8,6,0,5,2] [] [] t101295 = true := by
  dsimp only [t101295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140156_ok]
  decide +kernel
def t101294 : CertTree := (.advance 4 6 t140155)
theorem t101294_ok : checkTreeNode 12 85 11 [1,9,0,4,8,3,0,6,0,5,2] [] [] t101294 = true := by
  dsimp only [t101294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140155_ok]
  decide +kernel
def t101293 : CertTree := (.branch false t140151 [(4,t140152),(6,t140153),(8,t140154)])
theorem t101293_ok : checkTreeNode 12 85 11 [1,9,8,4,0,3,0,6,0,5,2] [] [] t101293 = true := by
  dsimp only [t101293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140151_ok,t140152_ok,t140153_ok,t140154_ok]
  decide +kernel
def t101292 : CertTree := (.branch false t140147 [(2,t140148),(4,t140149),(6,t140150)])
theorem t101292_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,6,10,5,2] [] [] t101292 = true := by
  dsimp only [t101292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140147_ok,t140148_ok,t140149_ok,t140150_ok]
  decide +kernel
def t101291 : CertTree := (.branch false t140143 [(2,t140144),(4,t140145),(8,t140146)])
theorem t101291_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,10,6,0,5,2] [] [] t101291 = true := by
  dsimp only [t101291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140143_ok,t140144_ok,t140145_ok,t140146_ok]
  decide +kernel
def t101290 : CertTree := (.branch false t140139 [(2,t140140),(6,t140141),(8,t140142)])
theorem t101290_ok : checkTreeNode 12 85 11 [1,8,0,4,10,3,0,6,0,5,2] [] [] t101290 = true := by
  dsimp only [t101290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140139_ok,t140140_ok,t140141_ok,t140142_ok]
  decide +kernel
def t101289 : CertTree := (.branch false t140135 [(4,t140136),(6,t140137),(8,t140138)])
theorem t101289_ok : checkTreeNode 12 85 11 [1,8,10,4,0,3,0,6,0,5,2] [] [] t101289 = true := by
  dsimp only [t101289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140135_ok,t140136_ok,t140137_ok,t140138_ok]
  decide +kernel
def t101288 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101288_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,6,0,5,2] [10] [] t101288 = true := by
  decide +kernel
def t101287 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t101287_ok : checkTreeNode 12 85 11 [1,0,0,4,0,3,6,10,8,5,2] [] [] t101287 = true := by
  decide +kernel
def t101286 : CertTree := (.conflictDup 4 6 8 10)
theorem t101286_ok : checkTreeNode 12 85 11 [1,0,0,4,10,3,6,0,8,5,2] [] [] t101286 = true := by
  decide +kernel
def t101285 : CertTree := (.branch false t140131 [(1,t140132),(4,t140133),(7,t140134)])
theorem t101285_ok : checkTreeNode 12 85 11 [1,0,10,4,0,3,6,0,8,5,2] [] [] t101285 = true := by
  dsimp only [t101285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140131_ok,t140132_ok,t140133_ok,t140134_ok]
  decide +kernel
def t101284 : CertTree := (.advance 0 2 t140130)
theorem t101284_ok : checkTreeNode 12 85 11 [1,10,0,4,0,3,6,0,8,5,2] [] [] t101284 = true := by
  dsimp only [t101284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140130_ok]
  decide +kernel
def t101283 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t101283_ok : checkTreeNode 12 85 11 [1,0,0,4,0,3,6,0,8,5,2] [10] [] t101283 = true := by
  decide +kernel
def t101282 : CertTree := (.branch false t140126 [(1,t140127),(4,t140128),(7,t140129)])
theorem t101282_ok : checkTreeNode 12 85 11 [1,0,8,4,0,3,6,0,10,5,2] [] [] t101282 = true := by
  dsimp only [t101282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140126_ok,t140127_ok,t140128_ok,t140129_ok]
  decide +kernel
def t101281 : CertTree := (.branch false t140122 [(1,t140123),(4,t140124),(8,t140125)])
theorem t101281_ok : checkTreeNode 12 85 11 [1,0,8,4,0,3,6,10,0,5,2] [] [] t101281 = true := by
  dsimp only [t101281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140122_ok,t140123_ok,t140124_ok,t140125_ok]
  decide +kernel
def t101280 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101280_ok : checkTreeNode 12 85 11 [1,0,8,4,10,3,6,0,0,5,2] [] [] t101280 = true := by
  decide +kernel
def t101279 : CertTree := (.advance 0 2 t140121)
theorem t101279_ok : checkTreeNode 12 85 11 [1,10,8,4,0,3,6,0,0,5,2] [] [] t101279 = true := by
  dsimp only [t101279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140121_ok]
  decide +kernel
def t101278 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101278_ok : checkTreeNode 12 85 11 [1,0,8,4,0,3,6,0,0,5,2] [10] [] t101278 = true := by
  decide +kernel
def t101277 : CertTree := (.branch false t140117 [(1,t140118),(4,t140119),(7,t140120)])
theorem t101277_ok : checkTreeNode 12 85 11 [1,0,6,4,0,3,9,0,8,5,2] [] [] t101277 = true := by
  dsimp only [t101277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140117_ok,t140118_ok,t140119_ok,t140120_ok]
  decide +kernel
def t101276 : CertTree := (.branch false t140113 [(1,t140114),(4,t140115),(8,t140116)])
theorem t101276_ok : checkTreeNode 12 85 11 [1,0,6,4,0,3,9,8,0,5,2] [] [] t101276 = true := by
  dsimp only [t101276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140113_ok,t140114_ok,t140115_ok,t140116_ok]
  decide +kernel
def t101275 : CertTree := (.advance 5 7 t140112)
theorem t101275_ok : checkTreeNode 12 85 11 [1,0,6,4,0,3,8,0,9,5,2] [] [] t101275 = true := by
  dsimp only [t101275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140112_ok]
  decide +kernel
def t101274 : CertTree := (.advance 5 7 t140111)
theorem t101274_ok : checkTreeNode 12 85 11 [1,0,6,4,0,3,8,9,0,5,2] [] [] t101274 = true := by
  dsimp only [t101274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140111_ok]
  decide +kernel
def t63354 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63354_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,0,9,6,5,2] [] [] t63354 = true := by
  decide +kernel
def t63353 : CertTree := (.conflictDup 2 4 5 7)
theorem t63353_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,9,0,6,5,2] [] [] t63353 = true := by
  decide +kernel
def t63352 : CertTree := (.conflictDup 3 5 8 11)
theorem t63352_ok : checkTreeNode 12 85 10 [1,0,8,4,9,3,0,0,6,5,2] [] [] t63352 = true := by
  decide +kernel
def t63351 : CertTree := (.dual 16 [(2,p 0x5d120e61e3148),(1,p 0x4cf1ce61a3148),(2,p 0x113c7398294a)] [])
theorem t63351_ok : checkTreeNode 12 85 10 [1,9,8,4,0,3,0,0,6,5,2] [] [] t63351 = true := by
  decide +kernel
def t63350 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t63350_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,0,0,6,5,2] [9] [] t63350 = true := by
  decide +kernel
def t63349 : CertTree := (.branch false t101300 [(2,t101301),(4,t101302),(6,t101303),(7,t101304)])
theorem t63349_ok : checkTreeNode 12 85 10 [1,8,0,4,0,3,0,0,6,5,2] [] [] t63349 = true := by
  dsimp only [t63349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101300_ok,t101301_ok,t101302_ok,t101303_ok,t101304_ok]
  decide +kernel
def t63348 : CertTree := (.conflictDup 6 8 8 10)
theorem t63348_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,8,6,9,5,2] [] [] t63348 = true := by
  decide +kernel
def t63347 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t63347_ok : checkTreeNode 12 85 10 [1,0,0,4,9,3,8,6,0,5,2] [] [] t63347 = true := by
  decide +kernel
def t63346 : CertTree := (.branch false t101296 [(1,t101297),(4,t101298),(8,t101299)])
theorem t63346_ok : checkTreeNode 12 85 10 [1,0,9,4,0,3,8,6,0,5,2] [] [] t63346 = true := by
  dsimp only [t63346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101296_ok,t101297_ok,t101298_ok,t101299_ok]
  decide +kernel
def t63345 : CertTree := (.advance 0 2 t101295)
theorem t63345_ok : checkTreeNode 12 85 10 [1,9,0,4,0,3,8,6,0,5,2] [] [] t63345 = true := by
  dsimp only [t63345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101295_ok]
  decide +kernel
def t63344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t63344_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,8,6,0,5,2] [9] [] t63344 = true := by
  decide +kernel
def t63343 : CertTree := (.conflictDup 3 6 7 9)
theorem t63343_ok : checkTreeNode 12 85 10 [1,0,0,4,8,3,0,6,9,5,2] [] [] t63343 = true := by
  decide +kernel
def t63342 : CertTree := (.conflictDup 3 6 6 8)
theorem t63342_ok : checkTreeNode 12 85 10 [1,0,0,4,8,3,9,6,0,5,2] [] [] t63342 = true := by
  decide +kernel
def t63341 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t63341_ok : checkTreeNode 12 85 10 [1,0,9,4,8,3,0,6,0,5,2] [] [] t63341 = true := by
  decide +kernel
def t63340 : CertTree := (.advance 0 2 t101294)
theorem t63340_ok : checkTreeNode 12 85 10 [1,9,0,4,8,3,0,6,0,5,2] [] [] t63340 = true := by
  dsimp only [t63340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101294_ok]
  decide +kernel
def t63339 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63339_ok : checkTreeNode 12 85 10 [1,0,0,4,8,3,0,6,0,5,2] [9] [] t63339 = true := by
  decide +kernel
def t63338 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63338_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,0,6,9,5,2] [] [] t63338 = true := by
  decide +kernel
def t63337 : CertTree := (.conflictDup 2 4 5 7)
theorem t63337_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,9,6,0,5,2] [] [] t63337 = true := by
  decide +kernel
def t63336 : CertTree := (.conflictDup 2 4 4 6)
theorem t63336_ok : checkTreeNode 12 85 10 [1,0,8,4,9,3,0,6,0,5,2] [] [] t63336 = true := by
  decide +kernel
def t63335 : CertTree := (.advance 0 2 t101293)
theorem t63335_ok : checkTreeNode 12 85 10 [1,9,8,4,0,3,0,6,0,5,2] [] [] t63335 = true := by
  dsimp only [t63335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101293_ok]
  decide +kernel
def t63334 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63334_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,0,6,0,5,2] [9] [] t63334 = true := by
  decide +kernel
def t63333 : CertTree := (.branch false t101288 [(2,t101289),(4,t101290),(6,t101291),(8,t101292)])
theorem t63333_ok : checkTreeNode 12 85 10 [1,8,0,4,0,3,0,6,0,5,2] [] [] t63333 = true := by
  dsimp only [t63333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101288_ok,t101289_ok,t101290_ok,t101291_ok,t101292_ok]
  decide +kernel
def t63332 : CertTree := (.branch false t101283 [(1,t101284),(2,t101285),(4,t101286),(7,t101287)])
theorem t63332_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,6,0,8,5,2] [] [] t63332 = true := by
  dsimp only [t63332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101283_ok,t101284_ok,t101285_ok,t101286_ok,t101287_ok]
  decide +kernel
def t63331 : CertTree := (.branch false t101278 [(1,t101279),(4,t101280),(7,t101281),(8,t101282)])
theorem t63331_ok : checkTreeNode 12 85 10 [1,0,8,4,0,3,6,0,0,5,2] [] [] t63331 = true := by
  dsimp only [t63331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101278_ok,t101279_ok,t101280_ok,t101281_ok,t101282_ok]
  decide +kernel
def t63330 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63330_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,0,9,8,5,2] [] [] t63330 = true := by
  decide +kernel
def t63329 : CertTree := (.advance 2 4 t101277)
theorem t63329_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,9,0,8,5,2] [] [] t63329 = true := by
  dsimp only [t63329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101277_ok]
  decide +kernel
def t63328 : CertTree := (.conflictDup 3 5 8 10)
theorem t63328_ok : checkTreeNode 12 85 10 [1,0,6,4,9,3,0,0,8,5,2] [] [] t63328 = true := by
  decide +kernel
def t63327 : CertTree := (.conflictDup 1 3 8 11)
theorem t63327_ok : checkTreeNode 12 85 10 [1,9,6,4,0,3,0,0,8,5,2] [] [] t63327 = true := by
  decide +kernel
def t63326 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t63326_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,0,0,8,5,2] [9] [] t63326 = true := by
  decide +kernel
def t63325 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63325_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,0,8,9,5,2] [] [] t63325 = true := by
  decide +kernel
def t63324 : CertTree := (.advance 2 4 t101276)
theorem t63324_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,9,8,0,5,2] [] [] t63324 = true := by
  dsimp only [t63324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101276_ok]
  decide +kernel
def t63323 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63323_ok : checkTreeNode 12 85 10 [1,0,6,4,9,3,0,8,0,5,2] [] [] t63323 = true := by
  decide +kernel
def t63322 : CertTree := (.conflictDup 0 2 2 4)
theorem t63322_ok : checkTreeNode 12 85 10 [1,9,6,4,0,3,0,8,0,5,2] [] [] t63322 = true := by
  decide +kernel
def t63321 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63321_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,0,8,0,5,2] [9] [] t63321 = true := by
  decide +kernel
def t63320 : CertTree := (.advance 2 4 t101275)
theorem t63320_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,8,0,9,5,2] [] [] t63320 = true := by
  dsimp only [t63320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101275_ok]
  decide +kernel
def t63319 : CertTree := (.advance 2 4 t101274)
theorem t63319_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,8,9,0,5,2] [] [] t63319 = true := by
  dsimp only [t63319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101274_ok]
  decide +kernel
def t63318 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63318_ok : checkTreeNode 12 85 10 [1,0,6,4,9,3,8,0,0,5,2] [] [] t63318 = true := by
  decide +kernel
def t63317 : CertTree := (.conflictDup 0 2 2 4)
theorem t63317_ok : checkTreeNode 12 85 10 [1,9,6,4,0,3,8,0,0,5,2] [] [] t63317 = true := by
  decide +kernel
def t63316 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63316_ok : checkTreeNode 12 85 10 [1,0,6,4,0,3,8,0,0,5,2] [9] [] t63316 = true := by
  decide +kernel
def t33810 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t33810_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,8,6,5,2] [] [] t33810 = true := by
  decide +kernel
def t33809 : CertTree := (.conflictDup 5 7 8 10)
theorem t33809_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,8,0,6,5,2] [] [] t33809 = true := by
  decide +kernel
def t33808 : CertTree := (.conflictDup 4 6 8 10)
theorem t33808_ok : checkTreeNode 12 85 9 [1,0,0,4,8,3,0,0,6,5,2] [] [] t33808 = true := by
  decide +kernel
def t33807 : CertTree := (.branch false t63350 [(1,t63351),(4,t63352),(6,t63353),(7,t63354)])
theorem t33807_ok : checkTreeNode 12 85 9 [1,0,8,4,0,3,0,0,6,5,2] [] [] t33807 = true := by
  dsimp only [t33807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63350_ok,t63351_ok,t63352_ok,t63353_ok,t63354_ok]
  decide +kernel
def t33806 : CertTree := (.advance 0 2 t63349)
theorem t33806_ok : checkTreeNode 12 85 9 [1,8,0,4,0,3,0,0,6,5,2] [] [] t33806 = true := by
  dsimp only [t33806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63349_ok]
  decide +kernel
def t33805 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t33805_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,0,6,5,2] [8] [] t33805 = true := by
  decide +kernel
def t33804 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t33804_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,6,8,5,2] [] [] t33804 = true := by
  decide +kernel
def t33803 : CertTree := (.branch false t63344 [(1,t63345),(2,t63346),(4,t63347),(8,t63348)])
theorem t33803_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,8,6,0,5,2] [] [] t33803 = true := by
  dsimp only [t33803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63344_ok,t63345_ok,t63346_ok,t63347_ok,t63348_ok]
  decide +kernel
def t33802 : CertTree := (.branch false t63339 [(1,t63340),(2,t63341),(6,t63342),(8,t63343)])
theorem t33802_ok : checkTreeNode 12 85 9 [1,0,0,4,8,3,0,6,0,5,2] [] [] t33802 = true := by
  dsimp only [t33802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63339_ok,t63340_ok,t63341_ok,t63342_ok,t63343_ok]
  decide +kernel
def t33801 : CertTree := (.branch false t63334 [(1,t63335),(4,t63336),(6,t63337),(8,t63338)])
theorem t33801_ok : checkTreeNode 12 85 9 [1,0,8,4,0,3,0,6,0,5,2] [] [] t33801 = true := by
  dsimp only [t33801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63334_ok,t63335_ok,t63336_ok,t63337_ok,t63338_ok]
  decide +kernel
def t33800 : CertTree := (.advance 0 2 t63333)
theorem t33800_ok : checkTreeNode 12 85 9 [1,8,0,4,0,3,0,6,0,5,2] [] [] t33800 = true := by
  dsimp only [t33800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63333_ok]
  decide +kernel
def t33799 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33799_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,6,0,5,2] [8] [] t33799 = true := by
  decide +kernel
def t33798 : CertTree := (.advance 5 7 t63332)
theorem t33798_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,0,8,5,2] [] [] t33798 = true := by
  dsimp only [t33798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63332_ok]
  decide +kernel
def t33797 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t33797_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,8,0,5,2] [] [] t33797 = true := by
  decide +kernel
def t33796 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t33796_ok : checkTreeNode 12 85 9 [1,0,0,4,8,3,6,0,0,5,2] [] [] t33796 = true := by
  decide +kernel
def t33795 : CertTree := (.advance 5 7 t63331)
theorem t33795_ok : checkTreeNode 12 85 9 [1,0,8,4,0,3,6,0,0,5,2] [] [] t33795 = true := by
  dsimp only [t33795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63331_ok]
  decide +kernel
def t33794 : CertTree := (.conflictDup 0 2 5 7)
theorem t33794_ok : checkTreeNode 12 85 9 [1,8,0,4,0,3,6,0,0,5,2] [] [] t33794 = true := by
  decide +kernel
def t33793 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t33793_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,0,0,5,2] [8] [] t33793 = true := by
  decide +kernel
def t33792 : CertTree := (.branch false t63326 [(1,t63327),(4,t63328),(6,t63329),(7,t63330)])
theorem t33792_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,0,0,8,5,2] [] [] t33792 = true := by
  dsimp only [t33792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63326_ok,t63327_ok,t63328_ok,t63329_ok,t63330_ok]
  decide +kernel
def t33791 : CertTree := (.branch false t63321 [(1,t63322),(4,t63323),(6,t63324),(8,t63325)])
theorem t33791_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,0,8,0,5,2] [] [] t33791 = true := by
  dsimp only [t33791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63321_ok,t63322_ok,t63323_ok,t63324_ok,t63325_ok]
  decide +kernel
def t33790 : CertTree := (.branch false t63316 [(1,t63317),(4,t63318),(7,t63319),(8,t63320)])
theorem t33790_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,8,0,0,5,2] [] [] t33790 = true := by
  dsimp only [t33790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63316_ok,t63317_ok,t63318_ok,t63319_ok,t63320_ok]
  decide +kernel
def t33789 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t33789_ok : checkTreeNode 12 85 9 [1,0,6,4,8,3,0,0,0,5,2] [] [] t33789 = true := by
  decide +kernel
def t33788 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t33788_ok : checkTreeNode 12 85 9 [1,8,6,4,0,3,0,0,0,5,2] [] [] t33788 = true := by
  decide +kernel
def t33787 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t33787_ok : checkTreeNode 12 85 9 [1,0,6,4,0,3,0,0,0,5,2] [8] [] t33787 = true := by
  decide +kernel
def t17039 : CertTree := (.branch false t33805 [(1,t33806),(2,t33807),(4,t33808),(6,t33809),(7,t33810)])
theorem t17039_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,0,6,5,2] [] [] t17039 = true := by
  dsimp only [t17039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33805_ok,t33806_ok,t33807_ok,t33808_ok,t33809_ok,t33810_ok]
  decide +kernel
def t17038 : CertTree := (.branch false t33799 [(1,t33800),(2,t33801),(4,t33802),(6,t33803),(8,t33804)])
theorem t17038_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,6,0,5,2] [] [] t17038 = true := by
  dsimp only [t17038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33799_ok,t33800_ok,t33801_ok,t33802_ok,t33803_ok,t33804_ok]
  decide +kernel
def t17037 : CertTree := (.branch false t33793 [(1,t33794),(2,t33795),(4,t33796),(7,t33797),(8,t33798)])
theorem t17037_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,6,0,0,5,2] [] [] t17037 = true := by
  dsimp only [t17037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33793_ok,t33794_ok,t33795_ok,t33796_ok,t33797_ok,t33798_ok]
  decide +kernel
def t17036 : CertTree := (.branch false t33787 [(1,t33788),(4,t33789),(6,t33790),(7,t33791),(8,t33792)])
theorem t17036_ok : checkTreeNode 12 85 8 [1,0,6,4,0,3,0,0,0,5,2] [] [] t17036 = true := by
  dsimp only [t17036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33787_ok,t33788_ok,t33789_ok,t33790_ok,t33791_ok,t33792_ok]
  decide +kernel
def t7905 : CertTree := (.advance 9 11 t17039)
theorem t7905_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,6,5,2] [] [] t7905 = true := by
  dsimp only [t7905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17039_ok]
  decide +kernel
def t7904 : CertTree := (.advance 9 11 t17038)
theorem t7904_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,6,0,5,2] [] [] t7904 = true := by
  dsimp only [t7904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17038_ok]
  decide +kernel
def t7903 : CertTree := (.advance 9 11 t17037)
theorem t7903_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,6,0,0,5,2] [] [] t7903 = true := by
  dsimp only [t7903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17037_ok]
  decide +kernel
def t7902 : CertTree := (.dual 9998 [(208,p 0x175d72ce612728839079a3082),(417,p 0x175d320e61072883906962882),(208,p 0x175d120e61072873906922082),(730,p 0x5d13c739848a1082),(937,p 0x1321080a1082)] [])
theorem t7902_ok : checkTreeNode 12 85 7 [1,0,0,4,6,3,0,0,0,5,2] [] [] t7902 = true := by
  decide +kernel
def t7901 : CertTree := (.advance 9 11 t17036)
theorem t7901_ok : checkTreeNode 12 85 7 [1,0,6,4,0,3,0,0,0,5,2] [] [] t7901 = true := by
  dsimp only [t7901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17036_ok]
  decide +kernel
def t7900 : CertTree := (.conflictDup 0 2 9 11)
theorem t7900_ok : checkTreeNode 12 85 7 [1,6,0,4,0,3,0,0,0,5,2] [] [] t7900 = true := by
  decide +kernel
def t7899 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t7899_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,0,5,2] [6] [] t7899 = true := by
  decide +kernel
def t3027 : CertTree := (.dual 48 [(2,p 0xbaebae49cc20e51e6962882),(1,p 0xbaeba641cc1ce51a5922082),(2,p 0xbaeba241cc1ce51a4922082),(3,p 0x5d74511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t3027_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,0,0,2] [5] [] t3027 = true := by
  decide +kernel
def t3026 : CertTree := (.branch false t7899 [(1,t7900),(2,t7901),(4,t7902),(6,t7903),(7,t7904),(8,t7905)])
theorem t3026_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,0,5,2] [] [] t3026 = true := by
  dsimp only [t3026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7899_ok,t7900_ok,t7901_ok,t7902_ok,t7903_ok,t7904_ok,t7905_ok]
  decide +kernel
end Pure12L85
